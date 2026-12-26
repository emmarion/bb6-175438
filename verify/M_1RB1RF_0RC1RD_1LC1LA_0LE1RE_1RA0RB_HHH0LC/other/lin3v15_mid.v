From L3 Require lin3e223_place lin3e257_gate lin3e257_measured lin3e259_index lin3e27_geo lin3e27_merge lin3e38_k2 lin3e38_sz lin3e42_fast lin3e504_hist lin3e548_cut lin3e551_gap lin3e668_law lin3e720_land lin3e722_cap lin3e722_price lin3e735_fee lin3e93_sweep lin3e9_unit lin3i09_slots.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e38_sz lin3e223_place lin3e257_measured lin3e504_hist lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e27_geo lin3e259_index lin3e548_cut lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lam2.
From L3 Require Import lin3e720_land lin3e722_price lin3e735_fee lin3e551_gap lin3e668_law lin3e257_gate lin3e42_fast lin3e548_cut lin3e504_hist lin3e259_index.
Local Open Scope nat_scope.
Lemma two_gap_big k C :
 7<=k -> firstOver k C -> 12<=C -> C mod 4=2 ->
 let '(_,G,_,_):=slots k C in (65*p4 (upperP k)+4<=Z.of_N G)%Z.
Proof.
 intros K F L M. rewrite (lin3i09_slots.slots_two k C L M). cbv zeta.
 set (u:=S (finalCall C)). set (v:=launch u).
 assert (V:v+2=C /\ 4*u+7<C).
 { unfold v,u,launch,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
   pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia. }
 assert (M1:S (markerAt 2 v)=markerAt 2 (S v)).
 { unfold markerAt,v,launch. rewrite !Nat.sub_diag,!Nat.add_0_l.
   pose proof (Nat.div_mod (4*S (S u)+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (4*S (S u)+1) 2 ltac:(lia)).
   pose proof (Nat.div_mod (S (4*S (S u))+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (S (4*S (S u))+1) 2 ltac:(lia)). lia. }
 assert (E:earlyPrice (upperP k) (outR (lowD k 3) (scaleR (lowD k 3) (lin3e504_hist.due k v)) (S (markerAt 2 v)))).
 { change (scaleR (lowD k 3) (lin3e504_hist.due k v)) with (lam2*lin3e504_hist.due k v+lin3e38_k2.kap2K k)%Z.
   rewrite <-(due_step k v ltac:(lia)),M1.
   exact (earlier k C (S v) K F ltac:(lia) ltac:(lia)). }
 destruct E as (Y0 & _).
 pose proof (regA_PL k 1 ltac:(lia)) as RA. change (RegA (upperP k)) in RA.
 pose proof (lin3e722_cap.og_full (upperP k) RA) as O. cbv zeta in O.
 pose proof (A_big (upperP k) (proj1 RA)) as Ab.
 unfold lin3e735_fee.middleFee. rewrite p4_eq.
 revert Y0 O Ab.
 generalize (outR (lowD k 3) (scaleR (lowD k 3) (lin3e504_hist.due k v)) (S (markerAt 2 v))),
  (lin3e27_merge.OGc (S (upperP k)) (KR (upperP k)) true),(4^Z.of_nat (upperP k))%Z.
 intros y o A Y0 O Ab. rewrite Z2N.id by nia. nia.
Qed.
