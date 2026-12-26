From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e41_tow lin3e38_up lin3e20_zone lin3e257_gate.
Import ListNotations.
From L3 Require Import lin3e261_pay lin3e257_counts lin3e258_forecast lin3e259_shape lin3e221_loop lin3e259_block lin3e283_scheme lin3e283_live lin3e263_age lin3e259_index lin3e257_measured lin3e258_scale lin3e259_linked lin3e259_origin lin3e263_rule lin3e283_age lin3e313_peel lin3e38_k2.
From Coq Require Import String.
From L3 Require Import lin3e319_cut lin3e340_class lin3e336_rows lin3e42_fast lin3e340_linked lin3e38_lvl.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition carry_gap d z Q r :=
 (Z.to_N (payment d r (recover d (clockAt Q) (countAt (source z) Q) r))-2)%N.
Local Transparent currentR.
Local Opaque mark payment recover outR.
Lemma dated_mark d f ds st hi t z Q r top :
 let rows:=d::f::ds in
 RegA (dP d) -> residues d ->
 TowD rows -> fixedClass d -> TInv rows (st::hi::t) ->
 Firstd d r (rsOf st) -> scheduled rows (st::hi::t) z Q top ->
 fullAt Q=true -> due_here d z Q r ->
 mark (Pnx (dP d)) (carry_gap d z Q r).
Proof.
 intros rows Y B L K T R [V _] Full Due.
 pose proof (proj1 (proj2 L)) as Ch.
 destruct (link_exists _ _ _ _ _ _ Ch T) as [u Init].
 pose proof (linked_summary d f st u r (proj1 L) K (proj1 Init) R) as E.
 destruct (proj2 V) as [C M]. rewrite marker_brief in M. rewrite brief_phase in C.
 cbv zeta in E. rewrite C,M in E. unfold carry_gap. rewrite (proj1 E).
 unfold fullAt in Full. apply Nat.eqb_eq in Full. rewrite Full in C.
 pose proof (proj2 (scalar_room d st r (proj1 L) (proj1 T) R)
   ltac:(rewrite M;exact Due)) as Z0.
 destruct st as [[[rs G] [g|]] [gf|]];try discriminate.
 exact (paid_mark d f rs G g gf u r Y B (proj1 L) (proj1 T) (proj1 Init) R Z0).
Qed.
Lemma tower_mark n N l Rt v A z Q top c f ds :
 let ka:=level n in let d:=lowD ka v in
 let rows:=d::f::ds in let r:=currentR ka A Q in
 residues d -> TowD rows -> DatedInv n N l Rt rows A z Q top c ->
 fullAt Q=true -> due_here d z Q r ->
 mark (PL ka 2) (carry_gap d z Q r).
Proof.
 intros ka d rows r B L [S0 [V [F _]]] Full Due.
 pose proof (schedule_length _ _ _ _ _ S0) as Len.
 fold ka r in S0,V,F,Len. destruct (rows_at rows z Q r top) as [|st [|hi t]];try discriminate Len.
 assert (K:(3<=ka)%nat) by (clear;unfold ka,level;lia).
 assert (R:RegA (dP d)) by exact (regA_PL ka 1 K).
 assert (H:fixedClass d) by exact (hres2_K ka K).
 pose proof (dated_mark d f ds st hi t z Q r top R B L H) as U.
 specialize (U V).
 specialize (U (proj2 F)).
 exact (U S0 Full Due).
Qed.
Definition paid195 := carry_gap (lowD 5 3) stamp5 195 (currentR 5 8 195).
Local Opaque DatedInv InvLd Firstd.
