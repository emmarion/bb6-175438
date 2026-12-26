From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e34_tr.
Import ListNotations.
From L3 Require Import lin3e257_budget lin3e258_forecast lin3e259_shape lin3e283_scheme.
From Coq Require Import String.
From L3 Require Import lin3e319_cut lin3e336_rows lin3e255_clock lin3e38_lvl lin3e339_middle lin3e11_inv lin3e341_stored.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition Back st es ts top :=
 es=[high5] /\ exists xs G ys H a b,
 let hi:lst:=(ys,H,Some a,Some b) in
 st=(xs,G,None,None) /\ ts=[hi] /\ brief hi=top /\
 List.length xs=24 /\ List.length ys=5 /\
 marks_ok (PL 5 2) (gapsOf (PL 5 2) (skipn 14 xs)) /\
 marks_ok (PL 5 3) (gapsOf (PL 5 3) ys) /\
 TInv [row5;high5] [st;hi].
Local Opaque InvLd marks_ok.
Theorem back195 low st es ts top :
 es=[high5] -> List.length low=1 ->
 TowD stack5 ->
 scheduled stack5 (List.app low (st::ts)) stamp5 195 top ->
 TInv stack5 (List.app low (st::ts)) ->
 Back st es ts top.
Proof.
 intros E L D X T.
 destruct low as [|s [|s' low]];try discriminate L.
 destruct ts as [|hi ts];[exact (False_rect _ (proj2 (proj2 X)))|].
 destruct X as [_ [(_ & A & M) [(_ & C & N0) [-> J]]]].
 rewrite brief_phase in A,C. rewrite marker_brief in M,N0.
 change (digit st=0) in A. change (digit hi=3) in C.
 change (List.length (rsOf st)=24) in M. change (List.length (rsOf hi)=5) in N0.
 pose proof (proj2 (proj2 T)) as I0.
 pose proof (proj2 (proj2 D)) as D0.
 pose proof (stored_marks row5 st (regPL 5 2 ltac:(clear;lia)) res_middle
    (proj1 D0) (proj1 I0)) as B.
 pose proof (stored_marks high5 hi (regPL 5 3 ltac:(clear;lia)) high_res
    (proj1 (proj2 (proj2 D0))) (proj1 (proj2 (proj2 I0)))) as U.
 split;[exact E|].
 destruct st as [[[xs G] [g|]] [gf|]];try discriminate A.
 destruct hi as [[[ys H] [a|]] [b|]];try discriminate C.
 exists xs,G,ys,H,a,b. exact (conj eq_refl (conj eq_refl (conj J (conj M (conj N0
  (conj (trim_marks _ _ 14 B) (conj U I0))))))).
Qed.
