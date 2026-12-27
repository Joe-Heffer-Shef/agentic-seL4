# What the experiment must print, in order. Each line is a regular expression.
# scripts/check_run.py reads the names below without running this.
finish_completion_text = """monitor: started
result S1 the client ran before the monitor: 0
result S2 capabilities that the monitor holds: 8
result S3 capabilities that the client holds: 2
result E1 the client's call has the badge in the specification: 1
result E2 the client's tool slot starts empty: 1
result F1 the buffer can be mapped without a new page table: 1
result E3 the monitor can give out a badge of its own: 1
result E4 a call to the tool has that badge: 1
result F2 the client reads what the monitor wrote: 1
result F3 the monitor reads what the client wrote: 1
result E5 revoking the monitor's copy works: 1
result E6 and empties the client's slot: 1
result F4 the buffer can be unmapped: 1
result F5 the client's next read faults: 1
result T1 the monitor can suspend the client: 1
experiment: done"""
start_completion_text = "experiment: "
