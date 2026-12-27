#!/bin/bash
# run job lines from stdin, 3 at a time
xargs -P 3 -I{} sh -c '/home/user/triangle-game/checks/sim2/sim2 {}'
