From Coq Require Import Arith ZArith Lia List NArith.
Import ListNotations.
From L3 Require Import lin3e38_sz lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e11_inv lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e336_rows lin3e34_tr lin3e38_up lin3e341_stored lin3e340_class lin3e257_budget lin3e41_tow lin3e344_last lin3e346_reset lin3e468_reset lin3e255_clock lin3e283_scheme lin3e420_clock lin3e259_shape lin3e258_forecast.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition last_shape U P top base R :=
 exists xs G ys a b,
 length xs=24 /\ length ys=5 /\ marks_ok U xs /\ mark P G /\ marks_ok P ys /\
 top=(5,(6*LpF P)%N,Some a,Some b) /\
 base=trailRuns (xs++[G]) (trailRuns (ys++[(6*LpF P)%N])
    (runsA P (Some a) (runsB P (Some b) R))).
Local Opaque marks_ok mark.
Lemma last_shape_at f g st ts s t d e top R :
 TowD [f;g] -> RegSz (dP f) -> RegSz (dP g) -> residues f -> residues g ->
 TInv [f;g] (st::ts) -> scheduled [d;e;f;g] (s::t::st::ts) fourMode 795 top ->
 Reserve (dP f) (brief st) ->
 last_shape (dP f) (dP g) top (runsZ (dP f) (zoneT [f;g] (st::ts) []) R) R.
Proof.
 intros D U V F H T [_ [_ [[_ [A B]] Tail]]] M.
 destruct ts as [|z ts];[contradiction|].
 destruct Tail as [[_ [C E]] [-> <-]].
 rewrite brief_phase in A,C. rewrite marker_brief in B,E.
 change (digit st=0) in A. change (digit z=3) in C.
 change (length (rsOf st)=24) in B. change (length (rsOf z)=5) in E.
 pose proof (stored_marks _ _ U F (proj1 D) (proj1 T)) as X.
 pose proof (proj1 (proj2 (proj2 T))) as I0.
 pose proof (stored_marks _ _ V H (proj1 (proj2 (proj2 D))) I0) as Y.
 destruct st as [[[xs G] [a0|]] [b0|]];try discriminate A.
 destruct z as [[[ys J] [a|]] [b|]];try discriminate C.
 pose proof (high_head _ _ _ _ _ I0) as L. subst J.
 pose proof (reserve_marker (dP f) G M) as K.
 pose proof (proj1 (proj1 (proj2 D))) as Eq.
 exists (gapsOf (dP f) xs),G,(gapsOf (dP g) ys),a,b.
 split;[unfold gapsOf;rewrite length_map;exact B|].
 split;[unfold gapsOf;rewrite length_map;exact E|].
 split;[exact X|]. split;[rewrite Eq;exact K|]. split;[exact Y|].
 split;[change (length ys=5) in E;cbn [brief];now rewrite E|].
 cbn [runsZ zoneT lvOf runsA runsB]. rewrite Eq. reflexivity.
Qed.
