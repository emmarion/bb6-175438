From L3 Require lin3e505_pay lin3e669_origin lin3e675_zero lin3e718_law lin3f16_older lin3f27_link lin3i42_link lin3x05_guard lin3x05_slotg lin3x93_slotg.
From L3 Require lin3e505_pay lin3e725_tag lin3e772_bounds lin3f10_guard lin3f27_link lin3i09_trail lin3i42_link lin3i49_form lin3v10_fold lin3v13_link lin3v13_scan lin3x05_site lin3x05_slot lin3x05_slotg.
From Coq Require Import Arith List ZArith NArith Lia.
From L3 Require Import lin3e9_unit lin3e714_train lin3e718_law.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e573_order lin3e659_bound lin3e663_drift lin3e664_head lin3e675_zero lin3e716_iter lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e669_origin lin3e699_guard lin3e699_bound lin3e696_room lin3e671_law lin3e663_rate lin3e720_land lin3f16_older.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker lastTurn.
Local Transparent lin3e675_zero.fitsRow.
Local Open Scope nat_scope.
(* lin3xh1_guard (written by work/lin3xh1/mkroot.py): the slots and the row guard behind an occupied root of contact at most 11/2 of 4^P (15 A <= 330 * 4^P in the charge),
   off the line: lin3x05_guard.occ_slots and lin3w43_guard.guard_any with lin3x93_slotg.slot_oneW / slot_threeW in the place of the bound 4 * 4^P.  k is a variable. *)
Theorem slots_w k :
 let C:=rootDate k in 7<=k -> 12<=C -> C mod 2=1 -> (2*lin3x05_guard.contact k<=11*4^Z.of_nat (upperP k))%Z ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k (S C)) /\
 (C mod 4=1 /\ lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.F1,3) \/
  C mod 4=3 /\ lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.FE,3)).
Proof.
 intros C K L Odd X. pose proof (root_date k K) as F. fold C in F.
 assert (XE:(2*lin3e505_pay.exitPay k C (markerAt 2 C)<=11*4^Z.of_nat (upperP k))%Z).
 { unfold lin3e505_pay.exitPay. rewrite <-(lin3e669_origin.bottom_cash k C ltac:(lia)). exact X. }
 assert (M:C mod 4=1 \/ C mod 4=3).
 { pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound C 4 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)). lia. }
 destruct M as [M|M].
 - destruct (lin3x93_slotg.slot_oneW k C K F L M XE) as [A B]. exact (conj A (or_introl (conj M B))).
 - destruct (lin3x93_slotg.slot_threeW k C K F L M XE) as [A B]. exact (conj A (or_intror (conj M B))).
Qed.
