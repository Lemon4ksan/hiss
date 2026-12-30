// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Lemon4ksan

// Multi-root namespace, external package, and import graph resolver with 3-state cycle detection.

import std;
import os;
import model.db;
import config.loader;
import .lexer;
import .parser;

struct DeclaredPkg {
    name: u8[..128] = [],
    root: u8[..512] = [],
}

struct ImportEnv {
    root_dir:       const u8[:],
    pkg_map:        const u8[:],
    cache_dir:      const u8[:],
    pkgs:           DeclaredPkg[>..]&,
    umbrella_allow: u8[..64][>..]&,
}

fn is_stdlib_import(name: const u8[:]) -> bool {
    if name == "std" || name == "os" || name == "json" || name == "math" { return true; }
    if name == "io" || name == "random" || name == "threads" { return true; }
    if name == "dictionary" || name == "slot_pool" || name == "slice_pool" { return true; }
    if name == "base64" || name == "binary" || name == "csv" || name == "exception" { return true; }
    if name == "ffi" || name == "mat" || name == "path" || name == "quat" { return true; }
    return name == "regex" || name == "time" || name == "vec";
}

fn norm_slashes(raw: const u8[:], out: u8[>..]&) {
    out.clear();
    for i in raw.len {
        let b = raw[i];
        out.push(if b == '\\' { '/' } else { b });
    }
}

fn strip_trailing_slashes(s: const u8[:]) -> const u8[:] {
    var cur = s;
    for step in s.len {
        guard cur.len > 1 && cur[dec_i64(cur.len)] == '/' else { break; }
        if cur.len == 3 && cur[1] == ':' { break; }
        cur = cur[..dec_i64(cur.len)];
    }
    return cur;
}

fn norm_dir_clean(raw: const u8[:], out: u8[>..]&) {
    var tmp: u8[>..] = [];
    norm_slashes(raw, tmp);
    let cleaned = strip_trailing_slashes(tmp[..]);
    out.clear();
    out.append(cleaned);
}

fn clean_display_path(raw: const u8[:], root_dir: const u8[:], out: u8[>..]&) {
    var norm: u8[>..] = [];
    norm_slashes(raw, norm);
    var s: const u8[:] = norm[..];
    if slice_starts_with(s, "./") { s = s[2..]; }
    if root_dir.len > 0 && root_dir != "." {
        var rbuf: u8[>..] = [];
        norm_dir_clean(root_dir, rbuf);
        if slice_starts_with(s, rbuf[..]) && s.len > rbuf.len && s[rbuf.len] == '/' {
            s = s[inc_i64(rbuf.len)..];
        }
    }
    for step in 4 {
        if slice_starts_with(s, "../") {
            s = s[3..];
        } else if slice_starts_with(s, "./") {
            s = s[2..];
        } else {
            break;
        }
    }
    out.clear();
    out.append(s);
}

fn dir_of_path(path: const u8[:]) -> const u8[:] {
    var last_slash: i64 = -1;
    for i in path.len {
        if path[i] == '/' || path[i] == '\\' {
            last_slash = i;
        }
    }
    guard last_slash > 0 && last_slash <= path.len else { return "."; }
    return path[..last_slash];
}

fn parent_of_dir(dir: const u8[:]) -> const u8[:] {
    if dir == "." || dir.len == 0 { return ".."; }
    if slice_ends_with(dir, "/..") || dir == ".." { return "../.."; }
    let parent = dir_of_path(dir);
    return if parent == dir { ".." } else { parent };
}

fn is_abs_path(s: const u8[:]) -> bool {
    if s.len == 0 { return false; }
    if s[0] == '/' || s[0] == '\\' { return true; }
    return s.len > 1 && s[1] == ':';
}

fn is_path_source(s: const u8[:]) -> bool {
    if s == "." || s == ".." { return true; }
    if slice_starts_with(s, "./") || slice_starts_with(s, "../") { return true; }
    if slice_starts_with(s, ".\\") || slice_starts_with(s, "..\\") { return true; }
    return is_abs_path(s);
}

fn join_path_2(dir: const u8[:], rel: const u8[:], out: u8[>..]&) {
    out.clear();
    if is_abs_path(rel) || dir.len == 0 || dir == "." {
        norm_slashes(rel, out);
        return;
    }
    var base: u8[>..] = [];
    norm_dir_clean(dir, base);
    var rbuf: u8[>..] = [];
    norm_slashes(rel, rbuf);
    var bs_end: i64 = base.len;
    var rs_off: i64 = 0;
    for step in 16 {
        let rs = rbuf[rs_off..];
        let bs = base[..bs_end];
        if slice_starts_with(rs, "./") {
            rs_off = add_i64(rs_off, 2);
        } else if rs == "." {
            rs_off = rbuf.len;
            break;
        } else if (slice_starts_with(rs, "../") || rs == "..") && bs.len > 0 && bs != "." && bs != ".." && !slice_ends_with(bs, "/..") {
            let ls = last_byte_idx(bs, '/');
            bs_end = if ls > 0 { ls } else { 0 };
            rs_off = if rs == ".." { rbuf.len } else { add_i64(rs_off, 3) };
        } else {
            break;
        }
    }
    let bs = base[..bs_end];
    let rs = rbuf[rs_off..];
    if bs.len == 0 {
        out.append(if rs.len > 0 { rs } else { "." });
        return;
    }
    out.append(bs);
    if rs.len > 0 {
        if out.len > 0 && out[dec_i64(out.len)] != '/' {
            out.push('/');
        }
        out.append(rs);
    }
}

fn find_existing_file(db: const CompilerDb&, disp_path: const u8[:], disk_path: const u8[:]) -> i32 {
    for i in db.files.len {
        let fid = i as i32;
        if text_of(db, db.files[fid].path_span) == disp_path {
            return fid;
        }
        if text_of(db, db.files[fid].disk_span) == disk_path {
            return fid;
        }
    }
    return -1;
}

fn add_source_text(db: CompilerDb&, disp_path: const u8[:], src: const u8[:], is_target: bool) -> i32 {
    let text_start = db.text.len as i32;
    db.text.append(src);
    let text_len = sub_i32(db.text.len as i32, text_start);
    let path_sp = put_text(db, disp_path);
    let fid = db.files.len as i32;
    db.files.push(SourceFile {
        path_span:   path_sp,
        disk_span:   path_sp,
        text_start:  text_start,
        text_len:    text_len,
        is_target:   is_target,
        visit_state: VisitState.Unvisited,
        ..
    });
    tokenize_file(db, fid);
    parse_module(db, fid);
    db.tokens.clear();
    db.files[fid].tok_start = 0;
    db.files[fid].tok_count = 0;
    return fid;
}

fn load_and_parse_file_pkg(
    db:          CompilerDb&,
    root_dir:    const u8[:],
    disk_path:   const u8[:],
    pkg_root:    const u8[:],
    is_target:   bool,
    is_umbrella: bool,
) -> i32 {
    var norm_disk: u8[>..] = [];
    norm_slashes(disk_path, norm_disk);
    var disp: u8[>..] = [];
    clean_display_path(norm_disk[..], root_dir, disp);
    let existing = find_existing_file(db, disp[..], norm_disk[..]);
    if existing >= 0 {
        if is_target {
            db.files[existing].is_target = true;
            db.files[existing].is_umbrella = false;
        } else if !is_umbrella && db.files[existing].is_umbrella {
            db.files[existing].is_umbrella = false;
            db.files[existing].visit_state = VisitState.Unvisited;
        }
        return existing;
    }
    let text_start = db.text.len;
    guard text_start <= 2147483647 else { return -1; }
    if !read_file(norm_disk[..], db.text) {
        db.text.resize(text_start);
        return -1;
    }
    let text_len = sub_i32(db.text.len as i32, text_start as i32);
    let path_sp = put_text(db, disp[..]);
    let disk_sp = put_text(db, norm_disk[..]);
    var norm_pkg: u8[>..] = [];
    norm_dir_clean(if pkg_root.len > 0 { pkg_root } else { root_dir }, norm_pkg);
    let pkg_sp = put_text(db, norm_pkg[..]);

    let fid = db.files.len as i32;
    db.files.push(SourceFile {
        path_span:     path_sp,
        disk_span:     disk_sp,
        pkg_root_span: pkg_sp,
        text_start:    text_start as i32,
        text_len:      text_len,
        is_target:     is_target,
        is_umbrella:   is_umbrella,
        visit_state:   VisitState.Unvisited,
        ..
    });
    tokenize_file(db, fid);
    parse_module(db, fid);
    db.tokens.clear();
    db.files[fid].tok_start = 0;
    db.files[fid].tok_count = 0;
    return fid;
}

fn load_and_parse_file(
    db:        CompilerDb&,
    root_dir:  const u8[:],
    disk_path: const u8[:],
    is_target: bool,
) -> i32 {
    return load_and_parse_file_pkg(db, root_dir, disk_path, root_dir, is_target, false);
}

fn try_pkg_candidates(base_dir: const u8[:], pkg: const u8[:], out: u8[>..]&) -> bool {
    var rel1: u8[>..] = [];
    rel1.append(pkg);
    rel1.append(".goose");
    join_path_2(base_dir, rel1[..], out);
    if file_exists(out[..]) { return true; }

    var rel2: u8[>..] = [];
    rel2.append(pkg);
    rel2.push('/');
    rel2.append(pkg);
    rel2.append(".goose");
    join_path_2(base_dir, rel2[..], out);
    return file_exists(out[..]);
}

// A package's entry, `<base>/<pkg>.goose`, its root `base` (goose's
// PackageRoot): goose looks in no `<base>/<pkg>/`.
fn try_pkg_candidates_with_root(
    base_dir: const u8[:],
    pkg:      const u8[:],
    pkg_out:  u8[>..]&,
    file_out: u8[>..]&,
) -> bool {
    var rel1: u8[>..] = [];
    rel1.append(pkg);
    rel1.append(".goose");
    join_path_2(base_dir, rel1[..], file_out);
    guard file_exists(file_out[..]) else { return false; }
    norm_dir_clean(base_dir, pkg_out);
    return true;
}

fn dotted_to_slash(dotted: const u8[:], slash_out: u8[>..]&, last_out: u8[>..]&) {
    slash_out.clear();
    last_out.clear();
    var last_dot: i64 = -1;
    for i in dotted.len {
        let b = dotted[i];
        if b == '.' {
            slash_out.push('/');
            last_dot = i;
        } else {
            slash_out.push(b);
        }
    }
    let tail_start = inc_i64(last_dot);
    if tail_start >= 0 && tail_start <= dotted.len {
        last_out.append(dotted[tail_start..]);
    }
}

// The module `a.b` under `base_dir`: `<base>/a/b.goose`, the one file goose
// looks for (goose_spec.md §11.1), and no `a/b/b.goose` or `a/b/mod.goose`.
fn try_dotted_in_base(base_dir: const u8[:], slash_rel: const u8[:], out: u8[>..]&) -> bool {
    var c1: u8[>..] = [];
    c1.append(slash_rel);
    c1.append(".goose");
    join_path_2(base_dir, c1[..], out);
    return file_exists(out[..]);
}

fn last_byte_idx(s: const u8[:], needle: u8) -> i64 {
    var pos: i64 = -1;
    for i in s.len {
        if s[i] == needle { pos = i; }
    }
    return pos;
}

fn is_ascii_alnum(b: u8) -> bool {
    return (b >= 'a' && b <= 'z') || (b >= 'A' && b <= 'Z') || (b >= '0' && b <= '9');
}

fn is_commit_hash(ref_str: const u8[:]) -> bool {
    guard ref_str.len >= 7 && ref_str.len <= 40 else { return false; }
    for b in ref_str {
        guard is_hex_byte(b) else { return false; }
    }
    return true;
}

fn append_hex8_fnv1a(s: const u8[:], out: u8[>..]&) {
    var h: u64 = 14695981039346656037;
    for b in s {
        h = (h ^ b) * 1099511628211;
    }
    let hi:  u32         = (h >> 32) as! u32;
    let hex: const u8[:] = "0123456789abcdef";
    var shift: u32 = 28;
    for step in 8 {
        let nib = (hi >> shift) & 15;
        out.push(hex[nib]);
        if shift >= 4 { shift = shift - 4; }
    }
}

fn parse_git_source(text: const u8[:], url_out: u8[>..]&, ref_out: u8[>..]&) -> bool {
    url_out.clear();
    ref_out.clear();
    guard text.len > 0 && !is_path_source(text) else { return false; }
    let at = last_byte_idx(text, '@');
    guard at > 0 && inc_i64(at) < text.len else { return false; }
    let ref_part = text[inc_i64(at)..];
    let repo = text[..at];
    guard slice_find(ref_part, ":") < 0 else { return false; }
    guard repo.len > 0 && ref_part.len > 0 else { return false; }
    guard repo[0] != '-' && ref_part[0] != '-' && ref_part[0] != '.' else { return false; }
    if slice_find(repo, "://") >= 0 || slice_find(repo, "@") >= 0 {
        url_out.append(repo);
    } else {
        var slashes: i32 = 0;
        for b in repo {
            if b == '/' { slashes = inc_i32(slashes); }
        }
        if slashes == 1 {
            url_out.append("https://github.com/");
            url_out.append(repo);
        } else if slashes >= 2 {
            url_out.append("https://");
            url_out.append(repo);
        } else {
            return false;
        }
    }
    guard url_out.len > 0 && url_out[0] != '-' else { return false; }
    ref_out.append(ref_part);
    return true;
}

fn is_safe_cache_key(key: const u8[:]) -> bool {
    guard key.len > 0 && key[0] != '/' else { return false; }
    var slashes: i32 = 0;
    for b in key {
        if b == '/' {
            slashes = inc_i32(slashes);
        } else if !(is_ascii_alnum(b) || b == '.' || b == '_' || b == '-') {
            return false;
        }
    }
    guard slashes == 2 else { return false; }
    var wrapped: u8[>..] = [];
    wrapped.push('/');
    wrapped.append(key);
    wrapped.push('/');
    return slice_find(wrapped[..], "/./") < 0 && slice_find(wrapped[..], "/../") < 0;
}

// The repository's part of a git source's directory in goose's cache
// (packages.h GitCacheKey): host/owner/repo for the usual URL, else the
// repository's name and a hash of the URL.
fn append_git_repo_key(url: const u8[:], out: u8[>..]&) {
    var k = url;
    let scheme = slice_find(k, "://");
    if scheme >= 0 && add_i64(scheme, 3) <= k.len {
        k = k[add_i64(scheme, 3)..];
    }
    for step in k.len {
        guard k.len > 0 && k[dec_i64(k.len)] == '/' else { break; }
        k = k[..dec_i64(k.len)];
    }
    if k.len > 4 && slice_ends_with(k, ".git") {
        k = k[..sub_i64(k.len, 4)];
    }
    if is_safe_cache_key(k) {
        out.append(k);
    } else {
        let ls = last_byte_idx(k, '/');
        let raw_repo = if ls >= 0 && inc_i64(ls) <= k.len { k[inc_i64(ls)..] } else { k };
        if raw_repo.len == 0 {
            out.append("repo");
        } else {
            for b in raw_repo {
                out.push(if is_ascii_alnum(b) || b == '.' || b == '_' || b == '-' { b } else { '_' });
            }
        }
        out.push('-');
        append_hex8_fnv1a(url, out);
    }
}

// A git source's directory in the cache goose v2026.6 writes: a commit by
// its first twelve digits, any other ref with its separators made `_`.
fn compute_git_cache_key(url: const u8[:], ref_str: const u8[:], out: u8[>..]&) {
    out.clear();
    append_git_repo_key(url, out);
    out.push('/');
    let eff_ref = if is_commit_hash(ref_str) && ref_str.len > 12 { ref_str[..12] } else { ref_str };
    for b in eff_ref {
        out.push(if b == '/' || b == '\\' { '_' } else { b });
    }
}

// The same in the cache of goose after v2026.6 (goose 55c1b442): a ref that
// is no commit keeps its lower-case letters, digits and `-`, and a `.`
// unless it is the last byte or the rest is `.tmp` or `.lock`; any other
// byte is `~` and its two hex digits (`V1` is `~561`, `release/v1`
// `release~2fv1`).
fn compute_git_cache_key_escaped(url: const u8[:], ref_str: const u8[:], out: u8[>..]&) {
    out.clear();
    append_git_repo_key(url, out);
    out.push('/');
    if is_commit_hash(ref_str) {
        out.append(if ref_str.len > 12 { ref_str[..12] } else { ref_str });
        return;
    }
    let hex: const u8[:] = "0123456789abcdef";
    for i in ref_str.len {
        let c = ref_str[i];
        let tail = ref_str[i..];
        let dot = c == '.' && inc_i64(i) < ref_str.len && tail != ".tmp" && tail != ".lock";
        if (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '-' || dot {
            out.push(c);
        } else {
            out.push('~');
            out.push(hex[c >> 4]);
            out.push(hex[c & 15]);
        }
    }
}

fn try_cache_dir_pkg(
    dir:      const u8[:],
    key:      const u8[:],
    imp_text: const u8[:],
    pkg_out:  u8[>..]&,
    file_out: u8[>..]&,
) -> bool {
    var pkg_dir: u8[>..] = [];
    join_path_2(dir, key, pkg_dir);
    return try_pkg_candidates_with_root(pkg_dir[..], imp_text, pkg_out, file_out);
}

// A git source's checkout under one cache base: in the directory goose
// after v2026.6 writes, else in the one goose v2026.6 wrote.
fn try_cache_base_pkg(
    base:      const u8[:],
    sub_pkg:   bool,
    cache_key: const u8[:],
    old_key:   const u8[:],
    imp_text:  const u8[:],
    pkg_out:   u8[>..]&,
    file_out:  u8[>..]&,
) -> bool {
    guard base.len > 0 else { return false; }
    var dir1: u8[>..] = [];
    if sub_pkg {
        join_path_2(base, "pkg", dir1);
    } else {
        norm_dir_clean(base, dir1);
    }
    if try_cache_dir_pkg(dir1[..], cache_key, imp_text, pkg_out, file_out) { return true; }
    return old_key != cache_key && try_cache_dir_pkg(dir1[..], old_key, imp_text, pkg_out, file_out);
}

fn locate_git_cached_pkg(
    cache_dir: const u8[:],
    cache_key: const u8[:],
    old_key:   const u8[:],
    imp_text:  const u8[:],
    pkg_out:   u8[>..]&,
    file_out:  u8[>..]&,
) -> bool {
    if cache_dir.len > 0 {
        if try_cache_base_pkg(cache_dir, false, cache_key, old_key, imp_text, pkg_out, file_out) { return true; }
        if try_cache_base_pkg(cache_dir, true, cache_key, old_key, imp_text, pkg_out, file_out) { return true; }
    }
    var env_val: u8[>..] = [];
    if env("GOOSE_CACHE", env_val) && env_val.len > 0 {
        if try_cache_base_pkg(env_val[..], false, cache_key, old_key, imp_text, pkg_out, file_out) { return true; }
        if try_cache_base_pkg(env_val[..], true, cache_key, old_key, imp_text, pkg_out, file_out) { return true; }
    }
    env_val.clear();
    if env("GOOSE_HOME", env_val) && env_val.len > 0 {
        if try_cache_base_pkg(env_val[..], true, cache_key, old_key, imp_text, pkg_out, file_out) { return true; }
    }
    env_val.clear();
    if env("USERPROFILE", env_val) && env_val.len > 0 {
        var gh: u8[>..] = [];
        join_path_2(env_val[..], ".goose", gh);
        if try_cache_base_pkg(gh[..], true, cache_key, old_key, imp_text, pkg_out, file_out) { return true; }
    }
    env_val.clear();
    if env("HOME", env_val) && env_val.len > 0 {
        var gh: u8[>..] = [];
        join_path_2(env_val[..], ".goose", gh);
        if try_cache_base_pkg(gh[..], true, cache_key, old_key, imp_text, pkg_out, file_out) { return true; }
    }
    return false;
}

fn lookup_pkg_map(pkg_map: const u8[:], key: const u8[:], out: u8[>..]&) -> bool {
    guard pkg_map.len > 0 && key.len > 0 else { return false; }
    var rest = pkg_map;
    for step in inc_i64(pkg_map.len) {
        guard rest.len > 0 else { break; }
        let line, tail, has_nl = split_at_str(rest, "\n");
        let eq = slice_find(line, "=");
        if eq > 0 && inc_i64(eq) < line.len {
            let k = trim_ascii_ws(line[..eq]);
            if k == key {
                norm_dir_clean(trim_ascii_ws(line[inc_i64(eq)..]), out);
                return true;
            }
        }
        if !has_nl { break; }
        rest = tail;
    }
    return false;
}

fn register_declared_pkg(pkgs: DeclaredPkg[>..]&, name: const u8[:], root: const u8[:]) {
    guard name.len > 0 && root.len > 0 else { return; }
    for i in pkgs.len {
        if pkgs[i].name[..] == name {
            copy_bounded_str(pkgs[i].root, root);
            return;
        }
    }
    var item = DeclaredPkg { .. };
    copy_bounded_str(item.name, name);
    copy_bounded_str(item.root, root);
    pkgs.push(item);
}

fn populate_pkg_map_entries(pkg_map: const u8[:], pkgs: DeclaredPkg[>..]&) {
    guard pkg_map.len > 0 else { return; }
    var rest = pkg_map;
    for step in inc_i64(pkg_map.len) {
        guard rest.len > 0 else { break; }
        let line, tail, has_nl = split_at_str(rest, "\n");
        let eq = slice_find(line, "=");
        if eq > 0 && inc_i64(eq) < line.len {
            let k = trim_ascii_ws(line[..eq]);
            var vnorm: u8[>..] = [];
            norm_dir_clean(trim_ascii_ws(line[inc_i64(eq)..]), vnorm);
            if k.len > 0 && vnorm.len > 0 && slice_find(k, "/") < 0 && slice_find(k, "@") < 0 {
                register_declared_pkg(pkgs, k, vnorm[..]);
            }
        }
        if !has_nl { break; }
        rest = tail;
    }
}

fn find_declared_pkg_root(pkgs: const DeclaredPkg[>..]&, name: const u8[:], out: u8[>..]&) -> bool {
    for i in pkgs.len {
        if pkgs[i].name[..] == name {
            out.clear();
            out.append(pkgs[i].root[..]);
            return true;
        }
    }
    return false;
}

fn resolve_sourced_import(
    env:       const ImportEnv&,
    cur_dir:   const u8[:],
    imp_text:  const u8[:],
    from_text: const u8[:],
    pkg_out:   u8[>..]&,
    file_out:  u8[>..]&,
) -> bool {
    var mapped: u8[>..] = [];
    if lookup_pkg_map(env.pkg_map, imp_text, mapped) || lookup_pkg_map(env.pkg_map, from_text, mapped) {
        return try_pkg_candidates_with_root(mapped[..], imp_text, pkg_out, file_out);
    }
    if is_path_source(from_text) {
        var base: u8[>..] = [];
        if from_text == "." {
            norm_dir_clean(cur_dir, base);
        } else if from_text == ".." {
            norm_dir_clean(parent_of_dir(cur_dir), base);
        } else {
            join_path_2(cur_dir, from_text, base);
        }
        return try_pkg_candidates_with_root(base[..], imp_text, pkg_out, file_out);
    }
    var url:     u8[>..] = [];
    var ref_str: u8[>..] = [];
    if parse_git_source(from_text, url, ref_str) {
        var cache_key: u8[>..] = [];
        var old_key:   u8[>..] = [];
        compute_git_cache_key_escaped(url[..], ref_str[..], cache_key);
        compute_git_cache_key(url[..], ref_str[..], old_key);
        return locate_git_cached_pkg(env.cache_dir, cache_key[..], old_key[..], imp_text, pkg_out, file_out);
    }
    // Neither a path nor a git source: goose rejects it.
    return false;
}

// `import a.b;` in a package that declares `a`, which is not the
// importing file's own: the declared package's `b.goose` (`a.goose` for
// `import a;`), as goose resolves it.
fn try_declared_pkg_module(
    ienv:     const ImportEnv&,
    eff_pkg:  const u8[:],
    imp_text: const u8[:],
    pkg_out:  u8[>..]&,
    file_out: u8[>..]&,
) -> bool {
    let first_seg, rest_dot, has_dot = split_at_str(imp_text, ".");
    var dep_root: u8[>..] = [];
    guard find_declared_pkg_root(ienv.pkgs, first_seg, dep_root) && dep_root[..] != eff_pkg else { return false; }
    guard has_dot else { return try_pkg_candidates_with_root(dep_root[..], first_seg, pkg_out, file_out); }
    var sub_slash: u8[>..] = [];
    var sub_last:  u8[>..] = [];
    dotted_to_slash(rest_dot, sub_slash, sub_last);
    guard try_dotted_in_base(dep_root[..], sub_slash[..], file_out) else { return false; }
    norm_dir_clean(dep_root[..], pkg_out);
    return true;
}

// An import without a source, as goose resolves it (ParseProgram): one with
// a leading dot in the importing file's directory; any other in the package
// its first name declares, else under the importing file's package root,
// else in the standard library (GOOSE_STDLIB). Goose looks nowhere else:
// not in the importing file's directory or its parents.
fn resolve_unsourced_import(
    ienv:          const ImportEnv&,
    cur_dir:       const u8[:],
    file_pkg_root: const u8[:],
    imp_text:      const u8[:],
    pkg_out:       u8[>..]&,
    file_out:      u8[>..]&,
) -> bool {
    let eff_pkg = if file_pkg_root.len > 0 { file_pkg_root } else { ienv.root_dir };
    var slash_rel: u8[>..] = [];
    var last_seg:  u8[>..] = [];
    if slice_starts_with(imp_text, ".") {
        dotted_to_slash(imp_text[1..], slash_rel, last_seg);
        guard try_dotted_in_base(cur_dir, slash_rel[..], file_out) else { return false; }
        norm_dir_clean(eff_pkg, pkg_out);
        return true;
    }
    if try_declared_pkg_module(ienv, eff_pkg, imp_text, pkg_out, file_out) { return true; }
    dotted_to_slash(imp_text, slash_rel, last_seg);
    if try_dotted_in_base(eff_pkg, slash_rel[..], file_out) {
        norm_dir_clean(eff_pkg, pkg_out);
        return true;
    }
    var stdlib_dir: u8[>..] = [];
    guard env("GOOSE_STDLIB", stdlib_dir) && stdlib_dir.len > 0 else { return false; }
    guard try_dotted_in_base(stdlib_dir[..], slash_rel[..], file_out) else { return false; }
    norm_dir_clean(stdlib_dir[..], pkg_out);
    return true;
}

fn push_umbrella_allow(allow: u8[..64][>..]&, name: const u8[:]) {
    guard name.len > 0 && name != "." && name != ".." else { return; }
    for i in allow.len {
        if allow[i][..] == name { return; }
    }
    var b: u8[..64] = [];
    copy_bounded_str(b, name);
    allow.push(b);
}

fn umbrella_allows_import(allow: const u8[..64][>..]&, imp_text: const u8[:]) -> bool {
    guard allow.len > 0 else { return true; }
    let first_seg, _, _ = split_at_str(imp_text, ".");
    for i in allow.len {
        if allow[i][..] == first_seg || allow[i][..] == imp_text {
            return true;
        }
    }
    return false;
}

fn should_follow_import(
    db:         const CompilerDb&,
    cfg:        const Config&,
    parent_fid: i32,
    imp_text:   const u8[:],
) -> bool {
    if is_stdlib_import(imp_text) { return false; }
    return cfg.follow_imports;
}

fn collect_sourced_pkgs_in_file(db: const CompilerDb&, env: ImportEnv&, file_id: i32) {
    guard file_id >= 0 && file_id < db.files.len else { return; }
    let mod_id = db.files[file_id].root_node;
    guard mod_id >= 0 && mod_id < db.nodes.len else { return; }
    var cur_dir_buf: u8[>..] = [];
    cur_dir_buf.append(dir_of_path(text_of(db, db.files[file_id].disk_span)));
    var child = db.nodes[mod_id].first;
    var pkg_dir:  u8[>..] = [];
    var file_buf: u8[>..] = [];
    for step in db.nodes.len {
        guard child >= 0 && child < db.nodes.len else { break; }
        if db.nodes[child].kind == AstKind.Import && db.nodes[child].aux_span.len > 0 {
            let imp_text = trim_ascii_ws(text_of(db, db.nodes[child].span));
            let from_text = trim_ascii_ws(text_of(db, db.nodes[child].aux_span));
            if !is_stdlib_import(imp_text)
                && resolve_sourced_import(env, cur_dir_buf[..], imp_text, from_text, pkg_dir, file_buf) {
                register_declared_pkg(env.pkgs, imp_text, pkg_dir[..]);
            }
        }
        child = db.nodes[child].next;
    }
}

// "imported module not found: crypto (from SorinS/goose-crypto@v1.0.0)".
fn record_import_not_found(db: CompilerDb&, child: i32, imp: const u8[:], from: const u8[:]) {
    var msg: u8[>..] = [];
    msg.append("imported module not found: ");
    msg.append(imp);
    if from.len > 0 {
        msg.append(" (from ");
        msg.append(from);
        msg.append(")");
    }
    record_diag(db, db.nodes[child].span, msg[..]);
}

fn resolve_and_load_dep_env(
    db:      CompilerDb&,
    cfg:     const Config&,
    ienv:    ImportEnv&,
    file_id: i32,
    child:   i32,
) -> i32 {
    var imp_buf:  u8[..256] = [];
    var from_buf: u8[..512] = [];
    copy_bounded_str(imp_buf, trim_ascii_ws(text_of(db, db.nodes[child].span)));
    copy_bounded_str(from_buf, trim_ascii_ws(text_of(db, db.nodes[child].aux_span)));
    guard should_follow_import(db, cfg, file_id, imp_buf[..]) else { return -1; }
    let is_umb = db.files[file_id].is_umbrella;
    var cur_dir_buf: u8[>..] = [];
    cur_dir_buf.append(dir_of_path(text_of(db, db.files[file_id].disk_span)));
    var file_pkg_buf: u8[>..] = [];
    file_pkg_buf.append(text_of(db, db.files[file_id].pkg_root_span));
    var pkg_dir: u8[>..] = [];
    var cand:    u8[>..] = [];
    if from_buf.len > 0 {
        if !resolve_sourced_import(ienv, cur_dir_buf[..], imp_buf[..], from_buf[..], pkg_dir, cand) {
            if !is_umb {
                record_import_not_found(db, child, imp_buf[..], from_buf[..]);
            }
            return -1;
        }
        register_declared_pkg(ienv.pkgs, imp_buf[..], pkg_dir[..]);
        if is_umb && !umbrella_allows_import(ienv.umbrella_allow, imp_buf[..]) {
            return -1;
        }
        return load_and_parse_file_pkg(db, ienv.root_dir, cand[..], pkg_dir[..], false, false);
    }
    if is_umb && !umbrella_allows_import(ienv.umbrella_allow, imp_buf[..]) {
        return -1;
    }
    if !resolve_unsourced_import(ienv, cur_dir_buf[..], file_pkg_buf[..], imp_buf[..], pkg_dir, cand) {
        if !is_umb {
            record_import_not_found(db, child, imp_buf[..], "");
        }
        return -1;
    }
    return load_and_parse_file_pkg(db, ienv.root_dir, cand[..], pkg_dir[..], false, false);
}

recursive fn handle_import_child_env(
    db:      CompilerDb&,
    cfg:     const Config&,
    env:     ImportEnv&,
    file_id: i32,
    mod_id:  i32,
    child:   i32,
) {
    let dep_id = resolve_and_load_dep_env(db, cfg, env, file_id, child);
    guard dep_id >= 0 && dep_id < db.files.len else { return; }
    if db.files[dep_id].visit_state == VisitState.Active {
        let haz = new_node(db, AstKind.UnresolvedHazard, db.nodes[child].span);
        db.nodes[haz].aux_span = put_text(db, "circular import cycle detected");
        append_child(db, mod_id, haz);
    } else if db.files[dep_id].visit_state == VisitState.Unvisited {
        visit_file_imports_env(db, cfg, env, dep_id);
    }
}

recursive fn visit_file_imports_env(
    db:      CompilerDb&,
    cfg:     const Config&,
    env:     ImportEnv&,
    file_id: i32,
) {
    guard file_id >= 0 && file_id < db.files.len else { return; }
    guard db.files[file_id].visit_state == VisitState.Unvisited else { return; }
    db.files[file_id].visit_state = VisitState.Active;

    let mod_id = db.files[file_id].root_node;
    var child = if mod_id >= 0 && mod_id < db.nodes.len { db.nodes[mod_id].first } else { -1 };
    let max_nodes = db.nodes.len;
    for step in max_nodes {
        guard child >= 0 && child < db.nodes.len else { break; }
        let next_child = db.nodes[child].next;
        if db.nodes[child].kind == AstKind.Import {
            handle_import_child_env(db, cfg, env, file_id, mod_id, child);
        }
        child = next_child;
    }
    db.files[file_id].visit_state = VisitState.Done;
}

fn visit_file_imports(
    db:       CompilerDb&,
    cfg:      const Config&,
    root_dir: const u8[:],
    file_id:  i32,
) {
    var pkgs:  DeclaredPkg[>..] = [];
    var allow: u8[..64][>..]    = [];
    populate_pkg_map_entries(cfg.pkg_map[..], pkgs);
    var env = ImportEnv {
        root_dir:       root_dir,
        pkg_map:        cfg.pkg_map[..],
        cache_dir:      cfg.cache_dir[..],
        pkgs:           pkgs,
        umbrella_allow: allow,
    };
    visit_file_imports_env(db, cfg, env, file_id);
}

fn locate_seed_path(root_dir: const u8[:], raw_path: const u8[:], out: u8[>..]&) -> bool {
    norm_slashes(raw_path, out);
    if file_exists(out[..]) { return true; }
    if root_dir.len > 0 && root_dir != "." {
        join_path_2(root_dir, raw_path, out);
        if file_exists(out[..]) { return true; }
    }
    join_path_2("../..", raw_path, out);
    return file_exists(out[..]);
}

fn base_name_of_path(path: const u8[:]) -> const u8[:] {
    var last_slash: i64 = -1;
    for i in path.len {
        if path[i] == '/' || path[i] == '\\' {
            last_slash = i;
        }
    }
    let start = inc_i64(last_slash);
    guard start >= 0 && start <= path.len else { return path; }
    return path[start..];
}

fn try_preload_named_mod_kind(
    db:          CompilerDb&,
    root_dir:    const u8[:],
    name:        const u8[:],
    is_umbrella: bool,
) {
    guard name.len > 0 && name != "." && name != ".." else { return; }
    var rfile: u8[>..] = [];
    rfile.append(name);
    rfile.append(".goose");
    var root_mod: u8[>..] = [];
    join_path_2(root_dir, rfile[..], root_mod);
    if file_exists(root_mod[..]) {
        load_and_parse_file_pkg(db, root_dir, root_mod[..], root_dir, false, is_umbrella);
    }
}

fn try_preload_named_mod(db: CompilerDb&, root_dir: const u8[:], name: const u8[:]) {
    try_preload_named_mod_kind(db, root_dir, name, false);
}

fn preload_target_pkg_aggregators(db: CompilerDb&, root_dir: const u8[:], t_disk: const u8[:]) {
    var norm_root: u8[>..] = [];
    norm_dir_clean(root_dir, norm_root);
    var cur_dir: u8[>..] = [];
    cur_dir.append(dir_of_path(t_disk));
    var dir_mod: u8[>..] = [];
    var pbuf:    u8[>..] = [];
    for step in 8 {
        if cur_dir.len == 0 || cur_dir[..] == "." { break; }
        dir_mod.clear();
        dir_mod.append(cur_dir[..]);
        dir_mod.append(".goose");
        if file_exists(dir_mod[..]) {
            load_and_parse_file(db, root_dir, dir_mod[..], false);
        }
        if cur_dir[..] == norm_root[..] { break; }
        let parent = parent_of_dir(cur_dir[..]);
        if parent == cur_dir[..] || parent == ".." || parent == "." || parent.len == 0 {
            break;
        }
        pbuf.clear();
        pbuf.append(parent);
        cur_dir.clear();
        cur_dir.append(pbuf[..]);
    }
    try_preload_named_mod(db, root_dir, base_name_of_path(norm_root[..]));
    let file_count = db.files.len;
    for fi in file_count {
        if db.files[fi].is_target {
            var ns_buf: u8[..128] = [];
            copy_bounded_str(ns_buf, trim_ascii_ws(text_of(db, db.files[fi].ns_span)));
            try_preload_named_mod(db, root_dir, ns_buf[..]);
        }
    }
}

fn resolve_import_graph(
    db:       CompilerDb&,
    cfg:      Config&,
    root_dir: const u8[:],
    targets:  const u8[:][:],
) -> bool {
    var t_disk: u8[>..] = [];
    for t_idx in targets.len {
        let t_raw = targets[t_idx];
        guard locate_seed_path(root_dir, t_raw, t_disk) else { return false; }
        let fid = load_and_parse_file(db, root_dir, t_disk[..], true);
        guard fid >= 0 else { return false; }
        if cfg.follow_imports {
            preload_target_pkg_aggregators(db, root_dir, t_disk[..]);
        }
    }
    var r_disk: u8[>..] = [];
    for r_idx in cfg.roots.len {
        let r_raw = cfg.roots[r_idx][..];
        if r_raw.len > 0 && locate_seed_path(root_dir, r_raw, r_disk) {
            load_and_parse_file(db, root_dir, r_disk[..], false);
        }
    }
    var pkgs:  DeclaredPkg[>..] = [];
    var allow: u8[..64][>..]    = [];
    populate_pkg_map_entries(cfg.pkg_map[..], pkgs);
    var env = ImportEnv {
        root_dir:       root_dir,
        pkg_map:        cfg.pkg_map[..],
        cache_dir:      cfg.cache_dir[..],
        pkgs:           pkgs,
        umbrella_allow: allow,
    };
    let initial_count = db.files.len;
    for i in initial_count {
        collect_sourced_pkgs_in_file(db, env, i as i32);
    }
    for i in initial_count {
        visit_file_imports_env(db, cfg, env, i as i32);
    }
    return true;
}

fn resolve_import_graph(db: CompilerDb&, cfg: Config&, root_dir: const u8[:]) -> bool {
    var empty: const u8[:][..1] = [];
    return resolve_import_graph(db, cfg, root_dir, empty[..]);
}
