From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require lin3xi2_seed lin3xi2_rear lin3e787_shift.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_ret lin3e20_asc lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e525_bridge lin3e526_path lin3e91_chain.
Import ListNotations.
From L3 Require Import lin3e673_left lin3e540_touch lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e223_cycle lin3e224_rear lin3e91_chain lin3e699_guard lin3e699_bound lin3e669_entry lin3e696_law lin3e671_law lin3e712_rest lin3e716_rise lin3e786_fields lin3xi2_seed lin3xi2_rear.
Local Open Scope nat_scope.
Local Opaque lastTurn lastRearB previousGaps.
(* lin3xi2_shift (gen_site.py): lin3e787_shift, bottom a variable *)
Definition atFailureB n U c :=
 let k:=level n in let q:=lastTurn k in
 rootRear k q (lastRearB k U) /\ partialSpace n q /\
 ~ gates k (20+8*(q+2)) (3+2*(q+2)) /\ lin3e787_shift.beforeShift n q (lastRearB k U) c.
Theorem visit_shiftB n U c :
 let k:=level n in let q:=lastTurn k in
 7<=k -> lastVisitB n U c ->
 exists dst,c -[tm]->+ dst /\ lin3e787_shift.beforeShift n q (lastRearB k U) dst.
Proof.
 intros k q K (R & z & T & post & H & W & Out).
 fold k q in H,W,Out. unfold onRoot in H.
 pose proof (proj1 (room_to_cross n K)) as L. fold k q in L.
 pose proof H as A. unfold freeAt in A. fold k in A. rewrite (proj2 (Nat.ltb_ge _ _) L) in A.
 pose proof (proj1 (proj2 (proj2 (proj2 (proj2 A))))) as Next.
 destruct (lin3e526_path.free_up _ _ _ _ _ _ H) as (s & x & Y & C & J & V & ->).
 unfold atDate in W.
 specialize (W (Z.of_N (bigToken s x)) Y s x J eq_refl ltac:(fold k in V;lia)).
 rewrite N2Z.id in W.
 destruct (W _ (finite_left n (Fb1R (S n)) q)) as (Bs & b & R0 & Run & Ge & B & Gap).
 unfold denZ in Gap. rewrite Out in Gap.
 eexists. split;[exact Run|]. split;[exact Next|].
 exists s,x,Bs,b,R0. exact (conj C (conj Ge (conj B (conj Gap eq_refl)))).
Qed.
Theorem root_failureB n U c :
 let k:=level n in 7<=k -> rootCase k (rootDate k) -> atRootB n U c ->
 exists dst,c -[tm]->+ dst /\ atFailureB n U dst.
Proof.
 intros k K Choice A.
 destruct (root_visitB n U c K Choice A) as (Rear & mid & Run & Visit).
 destruct (visit_shiftB n U mid K Visit) as (dst & Step & At).
 exists dst. split;[exact (evstep_progress_trans _ _ _ _ Run Step)|].
 pose proof (room_to_cross n K) as Room. fold k in Room.
 split;[exact Rear|]. split;[exact Room|]. split;[|exact At].
 intro Bad. pose proof (proj1 Room) as L. fold k in L.
 pose proof (proj1 (gates_exact k (lastTurn k) K ltac:(lia)) Bad) as E.
 rewrite (proj1 (proj2 (turn_spec k K))) in E. discriminate.
Qed.
