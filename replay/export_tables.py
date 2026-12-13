#!/usr/bin/env python3
"""Export the archived interval centers as deterministic CSVs."""
# version 1.00 · 20261213__10::57 ET · Preserve interval uncertainty in the source JSON.
import argparse
import csv
from decimal import Decimal
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def center(item):
    if isinstance(item, str) and item.startswith('['):
        return str(Decimal(item[1:].split()[0]))
    return item


def records(data):
    for name in ('rings','silent','windows','finalists','diffusion','hexamer'):
        yield name, data[name]
    yield 'newton', [data['newton']]
    yield 'mixture',[dict(cost=cost,quality=quality,intercept=value)
                     for cost,values in data['mixture'].items()
                     for quality,value in zip((16,64,256,1024),values)]


def export(target):
    data = json.loads((HERE/'reference/certificates.json').read_bytes())
    target.mkdir(exist_ok=True)
    for label, series in records(data):
        with (target/(label+'.csv')).open('w',newline='',encoding='utf8') as handle:
            out = csv.writer(handle,lineterminator='\n')
            out.writerow(series[0].keys())
            for record in series:
                out.writerow(center(record[key]) for key in series[0])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--out',required=True,type=Path)
    args = parser.parse_args()
    export(args.out)


if __name__ == '__main__':
    main()
