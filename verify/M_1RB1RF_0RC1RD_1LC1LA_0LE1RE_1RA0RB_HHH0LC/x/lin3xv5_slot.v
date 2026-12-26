From L3 Require lin3e223_place lin3e257_div lin3e257_gate lin3e257_measured lin3e259_index lin3e271_full lin3e27_geo lin3e38_k2 lin3e38_lvl lin3e42_fast lin3e504_hist lin3e505_pay lin3e507_seq lin3e548_cut lin3e549_bounds lin3e549_second lin3e551_gap lin3e557_fields lin3e668_law lin3e669_origin lin3e715_saved lin3e720_land lin3e722_price lin3e724_origin lin3f27_link lin3i09_slots lin3i42_link lin3x05_carry lin3x05_slot lin3x05_slotg lin3x93_wide lin3xv5_poly.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e38_lvl lin3e223_place lin3e257_measured lin3e504_hist lin3e669_origin lin3e715_saved.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e27_geo lin3e259_index lin3e548_cut.
Local Open Scope nat_scope.
Local Opaque lam2.
From L3 Require Import lin3e720_land lin3e722_price lin3e724_origin lin3e668_law lin3e257_gate lin3e505_pay lin3e548_cut lin3e504_hist lin3e38_lvl lin3e259_index lin3i09_slots lin3e549_second lin3e549_bounds lin3e557_fields lin3e507_seq lin3e551_gap lin3e271_full lin3e38_k2 lin3e42_fast lin3x05_slot.
Local Open Scope nat_scope.
Local Transparent lam2.
From Coq Require Import Bool.
From L3 Require Import lin3x05_carry lin3x05_slotg lin3x93_wide lin3xv5_poly.
Local Open Scope nat_scope.
(* lin3xv5_slot (lin3xv5): lin3x93_slotg.slot_oneW (the slots after a C = 1 mod 4 root) for a contact up to 6 * 4^P in the place of 11/2 * 4^P.  Same proof, lin3xv5_poly's steps. *)
Lemma root_wideV k C :
 let x:=exitPay k C (markerAt 2 C) in 7<=k -> 3<=C -> (x<=6*4^Z.of_nat (upperP k))%Z -> widePriceV (upperP k) x.
Proof.
 intros x K L X.
 assert (J:markerAt 2 C<C).
 { unfold markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). lia. }
 split;[exact (pay_floor k C (markerAt 2 C) K ltac:(lia) ltac:(lia))|]. split;[exact X|].
 unfold x. rewrite <-(mark_out k _ _ ltac:(lia)),<-(bottom_price k _ _ ltac:(lia)). exact (lin3e715_saved.marker_digit k C _ K J).
Qed.
Theorem slot_oneV k C :
 let x:=exitPay k C (markerAt 2 C) in
 7<=k -> firstOver k C -> 12<=C -> C mod 4=1 -> (x<=6*4^Z.of_nat (upperP k))%Z ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k (S C)) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.F1,3).
Proof.
 intros x K F L M X. pose proof (root_wideV k C K ltac:(lia) X) as Wx. fold x in Wx.
 pose proof (launch_one C L M) as E.
 pose proof (slots_two k (S C) ltac:(lia) (mod_next C 1 M ltac:(lia))) as S2.
 rewrite (final_same C L ltac:(lia)) in S2. cbv zeta in S2.
 set (u:=S (finalCall C)) in *. set (v:=launch u) in *.
 assert (U:4*u+7<C) by (rewrite E;unfold v,launch;lia).
 assert (J:S (markerAt 2 v)=markerAt 2 C).
 { rewrite E. unfold markerAt,v,launch.
   pose proof (Nat.div_mod (4*S (S u)+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (4*S (S u)+1) 2 ltac:(lia)).
   pose proof (Nat.div_mod (S (4*S (S u))+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (4*S (S u))+1) 2 ltac:(lia)). lia. }
 assert (Xe:outR (lowD k 3) (scaleR (lowD k 3) (lin3e504_hist.due k v)) (S (markerAt 2 v))=x).
 { change (scaleR (lowD k 3) (lin3e504_hist.due k v)) with (lam2*lin3e504_hist.due k v+lin3e38_k2.kap2K k)%Z.
   rewrite <-(due_step k v ltac:(lia)). rewrite J. unfold x,exitPay. rewrite E at 2. reflexivity. }
 rewrite Xe in S2. rewrite S2. split;[|reflexivity]. unfold lin3i42_link.botOKG.
 pose proof (earlier k C v K F ltac:(unfold v,launch;lia) ltac:(lia)) as A0.
 pose proof (return_price k C u K F U) as Rt. pose proof (regA_PL k 1 ltac:(lia)) as R. change (PL k 1) with (upperP k) in R.
 pose proof (wide_savedV (upperP k) _ x _ R (quarter k) A0 Wx (rich_richW _ _ Rt)) as S0. cbv zeta in S0.
 split;[reflexivity|]. split;[exact (quarter k)|]. split;[exact (wide_middleV _ _ R (quarter k) Wx)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 R))|exact (proj2 S0)].
Qed.
