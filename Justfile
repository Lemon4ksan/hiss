# Task runner recipes for hiss

set windows-shell := ["powershell.exe", "-NoLogo", "-ExecutionPolicy", "Bypass", "-Command"]

default:
    @just --list

check target=".":
    goose-lit check "{{ target }}"

test pattern="tests":
    goose-lit "{{ pattern }}"

lit pattern="tests":
    goose-lit "{{ pattern }}"

crap target="." threshold="25.0":
    goose-lit crap "{{ target }}" --threshold {{ threshold }}

fmt:
    goose format .

fmt-check:
    goose format --check .

[unix]
build-cli:
    mkdir -p bin
    goose build -O2 -o bin/hiss cli/main.goose

[windows]
build-cli:
    New-Item -ItemType Directory -Force -Path bin | Out-Null
    $env:GOOSE_CC = (Resolve-Path tools/gcc_noavx.cmd).Path; goose build -O2 -o bin/hiss.exe cli/main.goose

[working-directory: 'lean']
lean-build:
    lake build

lean-gen:
    python tools/lean_gen.py

lean-gen-check:
    python tools/lean_gen.py --check

lean-test: build-cli lean-gen
    cd lean; lake build Hiss HissTests HissAnserProofs HissIcuProofs

anser-gen:
    python tools/verify_anser.py

anser-gen-check:
    python tools/verify_anser.py --check

anser-proofs:
    cd lean; lake build HissAnserProofs

icu-gen:
    python tools/verify_icu.py

icu-gen-check:
    python tools/verify_icu.py --check

verify-all: fmt-check check test build-cli lean-gen-check anser-gen-check license-check
    cd lean; lake build Hiss HissTests HissAnserProofs HissIcuProofs

license-check:
    python tools/licensing.py --check

license-fix:
    python tools/licensing.py --fix

lint:
    ruff check tools/
