From BusyCoq Require TM.
From L3 Require lin3e447_six lin3e454_base lin3e462_span lin3e463_depth lin3e463_keep lin3r_rules.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e447_six lin3e454_base.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque bottomSix.
From L3 Require Import lin3e462_span lin3e463_keep lin3e463_depth.
Local Open Scope nat_scope.
Definition saved6 base c :=
 Store 2 false bottomSix 3 24 801 prefix6 (stack6 base) c.
Local Opaque Store lin3e445_root.RootBoth.
Theorem stack_span6 base c : saved6 base c ->
 exists dst, c -[tm]->+ dst /\ Store 2 false bottomSix 3 24 823 prefix6 (stack6 base) dst.
Proof.
 intro H.
 exact (proj2 (lin3e463_depth.all_depths 8 ltac:(lia)) 2 false bottomSix 3 24 prefix6 (stack6 base)
   801 c 22 ltac:(lia) ltac:(change (0<22<=32);lia)
   (fun q K=>conj (range6 q K) (push_row base q K)) H).
Qed.
