From L3 Require lin3e20_zone lin3e223_place lin3e257_gate lin3e257_measured lin3e259_index lin3e27_geo lin3e288_reserve lin3e38_k2 lin3e504_hist lin3e505_pay lin3e525_tick lin3e548_cut lin3e549_second lin3e551_gap lin3e668_law lin3e720_land lin3e722_price lin3e724_origin lin3e735_fee lin3e93_sweep lin3f27_link lin3i09_slots lin3i20_kinds lin3v10_slot.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e223_place lin3e257_measured lin3e504_hist lin3e525_tick lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e27_geo lin3e259_index lin3e548_cut lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lam2.
From L3 Require Import lin3e720_land lin3e722_price lin3e724_origin lin3e735_fee lin3e551_gap lin3e668_law lin3e257_gate lin3e505_pay lin3e548_cut lin3e288_reserve lin3e504_hist lin3e549_second lin3e259_index lin3v10_slot lin3i09_slots.
Local Open Scope nat_scope.
Lemma launch_one C : 12<=C -> C mod 4=1 -> C=S (launch (S (finalCall C))).
Proof.
 intros L M. unfold launch,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Lemma final_same C : 12<=C -> C mod 4<>3 -> finalCall (S C)=finalCall C.
Proof.
 intros L M. unfold finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)). pose proof (Nat.div_mod (S C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound C 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (S C-12) 4 ltac:(lia)). lia.
Qed.
Lemma final_next C : 12<=C -> C mod 4=3 -> finalCall (S C)=S (finalCall C).
Proof.
 intros L M. unfold finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)). pose proof (Nat.div_mod (S C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (S C-12) 4 ltac:(lia)). lia.
Qed.
Lemma mod_next C a : C mod 4=a -> a<3 -> S C mod 4=S a.
Proof.
 intros M A. pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.div_mod (S C) 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound (S C) 4 ltac:(lia)). lia.
Qed.
Lemma mark_odd C : C mod 2=1 -> markerAt 2 (S C)=markerAt 2 C.
Proof.
 intro M. unfold markerAt. pose proof (Nat.div_mod C 2 ltac:(lia)).
 pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (C+1) 2 ltac:(lia)).
 pose proof (Nat.div_mod (S C+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S C+1) 2 ltac:(lia)). lia.
Qed.
Theorem slots_step k C :
 let P:=upperP k in let x:=exitPay k C (markerAt 2 C) in
 7<=k -> firstOver k C -> 12<=C -> C mod 4=1 ->
 exists G a,rich P G /\ (0<=a)%Z /\
  slots k C=(markerAt 2 C,sixGap P,Some (hold P G a),None) /\
  slots k (S C)=(markerAt 2 (S C),middleFee P x,None,Some (save P G a x)).
Proof.
 intros P x K F L M. pose proof (launch_one C L M) as E.
 assert (O2:C mod 2=1).
 { pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.div_mod C 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound C 2 ltac:(lia)). lia. }
 rewrite (mark_odd C O2).
 pose proof (slots_one k C L M) as S1.
 pose proof (slots_two k (S C) ltac:(lia) (mod_next C 1 M ltac:(lia))) as S2.
 rewrite (final_same C L ltac:(lia)) in S2. cbv zeta in S1,S2.
 set (u:=S (finalCall C)) in *. set (v:=launch u) in *.
 assert (U:4*u+7<C) by (rewrite E;unfold v,launch;lia).
 assert (J:S (markerAt 2 v)=markerAt 2 C).
 { rewrite E. unfold markerAt,v,launch.
   pose proof (Nat.div_mod (4*S (S u)+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (4*S (S u)+1) 2 ltac:(lia)).
   pose proof (Nat.div_mod (S (4*S (S u))+1) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (4*S (S u))+1) 2 ltac:(lia)). lia. }
 assert (X:outR (lowD k 3) (scaleR (lowD k 3) (lin3e504_hist.due k v)) (S (markerAt 2 v))=x).
 { change (scaleR (lowD k 3) (lin3e504_hist.due k v)) with (lam2*lin3e504_hist.due k v+lin3e38_k2.kap2K k)%Z.
   rewrite <-(due_step k v ltac:(lia)).
   rewrite J. unfold x,exitPay. rewrite E at 2. reflexivity. }
 rewrite X,J in S2. rewrite J in S1.
 exists (Z.to_N (normalGap k u)),(outR (lowD k 3) (lin3e504_hist.due k v) (markerAt 2 v)).
 pose proof (earlier k C v K F ltac:(unfold v,launch;lia) ltac:(lia)) as (A0 & _).
 split;[|split;[exact A0|split;[exact S1|exact S2]]].
 pose proof (lin3i20_kinds.rich_tagged _ _ (return_price k C u K F U)) as T.
 pose proof (return_price k C u K F U) as ((Lo & _) & _).
 unfold rich. rewrite Z2N.id by (pose proof (lin3f27_link.p4_nonneg (Pnx (upperP k)));lia).
 refine (Z.le_trans _ _ _ _ Lo).
 fold P. unfold Pnx. rewrite !p4_eq.
 replace (Z.of_nat (4*P+8))%Z with (Z.of_nat P+Z.of_nat P+(2*Z.of_nat P+8))%Z by lia.
 rewrite !Z.pow_add_r by lia. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia)).
 replace (2*Z.of_nat P)%Z with (Z.of_nat P+Z.of_nat P)%Z by lia. rewrite Z.pow_add_r by lia.
 change (4^8)%Z with 65536%Z. nia.
Qed.
