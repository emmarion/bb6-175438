From L3 Require lin3e20_zone lin3e223_place lin3e257_div lin3e257_gate lin3e257_measured lin3e259_index lin3e271_full lin3e27_geo lin3e35_kap lin3e38_k2 lin3e38_lvl lin3e42_fast lin3e504_hist lin3e505_pay lin3e507_seq lin3e548_cut lin3e549_bounds lin3e549_second lin3e551_gap lin3e557_fields lin3e668_law lin3e669_origin lin3e715_saved lin3e720_land lin3e722_price lin3e724_origin lin3e724_tok lin3f27_link lin3i09_slots lin3i20_kinds lin3i42_link lin3x05_carry lin3x05_slot lin3x05_wide.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e35_kap lin3e38_lvl lin3e223_place lin3e257_measured lin3e504_hist lin3e669_origin lin3e715_saved.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e27_geo lin3e259_index lin3e548_cut.
Local Open Scope nat_scope.
Local Opaque lam2.
From L3 Require Import lin3e720_land lin3e722_price lin3e724_origin lin3e724_tok lin3e668_law lin3e257_gate lin3e505_pay lin3e548_cut lin3e504_hist lin3e38_lvl lin3e259_index lin3i09_slots lin3e549_second lin3e549_bounds lin3e557_fields lin3e507_seq lin3e551_gap lin3e271_full lin3e38_k2 lin3e42_fast lin3x05_slot.
Local Open Scope nat_scope.
Local Transparent lam2.
From Coq Require Import Bool.
From L3 Require Import lin3x05_wide lin3x05_carry.
Local Open Scope nat_scope.
Lemma quarter k : upperP k mod 4=0.
Proof. apply Nat.Lcm0.mod_divide. exists (PK k+2). unfold upperP,Pnx. lia. Qed.
Lemma root_wide k C :
 let x:=exitPay k C (markerAt 2 C) in 7<=k -> 3<=C -> (x<=4*4^Z.of_nat (upperP k))%Z -> widePrice (upperP k) x.
Proof.
 intros x K L X.
 assert (J:markerAt 2 C<C).
 { unfold markerAt. pose proof (Nat.div_mod (C+1) 2 ltac:(lia)). lia. }
 split;[exact (pay_floor k C (markerAt 2 C) K ltac:(lia) ltac:(lia))|]. split;[exact X|].
 unfold x. rewrite <-(mark_out k _ _ ltac:(lia)),<-(bottom_price k _ _ ltac:(lia)). exact (lin3e715_saved.marker_digit k C _ K J).
Qed.
Theorem slot_one k C :
 let x:=exitPay k C (markerAt 2 C) in
 7<=k -> firstOver k C -> 12<=C -> C mod 4=1 -> (x<=4*4^Z.of_nat (upperP k))%Z ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k (S C)) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.F1,3).
Proof.
 intros x K F L M X. pose proof (root_wide k C K ltac:(lia) X) as Wx. fold x in Wx.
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
 pose proof (wide_saved (upperP k) _ x _ R (quarter k) A0 Wx Rt) as S0. cbv zeta in S0.
 split;[reflexivity|]. split;[exact (quarter k)|]. split;[exact (wide_middle _ _ R (quarter k) Wx)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 R))|exact (proj2 S0)].
Qed.
Theorem next_rich k u :
 let d:=rootAge u in
 7<=k -> firstOver k (callDate u) -> (exitPay k (callDate u) (S (S d))<=4*4^Z.of_nat (upperP k))%Z ->
 richToken (upperP k) (normalGap k (S u)).
Proof.
 intros d K F X. pose proof (over_token k u K) as T. cbv zeta in T. fold d in T.
 assert (EC:callDate u=2*d+3) by (unfold callDate,d,rootAge;lia).
 assert (Mk:S (S d)=markerAt 2 (callDate u)) by (rewrite EC;unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia).
 replace (normalGap k (S u)) with (lin3e257_div.token (upperP k) (exitPay k (callDate u) (S (S d))) (fee k d)-2)%Z by lia.
 rewrite Mk in X |- *. pose proof (root_wide k (callDate u) K ltac:(unfold callDate;lia) X) as Wx.
 change (fee k d) with (train_cost (upperP k) (exitPay k (2*d+1) (S d)) (exitPay k (2*d+2) (S d))).
 refine (wide_band (upperP k) _ _ _ (regA_PL k 1 ltac:(lia)) (quarter k) _ _ Wx).
 - replace (S d) with (markerAt 2 (2*d+1)) by (unfold markerAt;cbn [Nat.sub Nat.add];symmetry;apply (Nat.div_unique _ _ _ 0);lia).
   exact (earlier k (callDate u) (2*d+1) K F ltac:(unfold d,rootAge;lia) ltac:(lia)).
 - replace (S d) with (markerAt 2 (2*d+2)) by (unfold markerAt;cbn [Nat.sub Nat.add];symmetry;apply (Nat.div_unique _ _ _ 1);lia).
   exact (earlier k (callDate u) (2*d+2) K F ltac:(unfold d,rootAge;lia) ltac:(lia)).
Qed.
Theorem slot_three k C :
 let x:=exitPay k C (markerAt 2 C) in
 7<=k -> firstOver k C -> 12<=C -> C mod 4=3 -> (x<=4*4^Z.of_nat (upperP k))%Z ->
 lin3i42_link.botOKG (upperP k) (lin3f27_link.FE,3) (slots k (S C)) /\
 lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.FE,3).
Proof.
 intros x K F L M X. pose proof (call_date C L M) as CD. set (u:=S (finalCall C)) in *.
 rewrite (slots_next k C L M). fold u. split;[|reflexivity]. unfold lin3i42_link.botOKG.
 split;[|exact Logic.I].
 assert (Mk:S (S (rootAge u))=markerAt 2 C).
 { rewrite CD. unfold markerAt,callDate,rootAge. cbn [Nat.sub]. rewrite Nat.add_0_l. apply (Nat.div_unique _ _ _ 0);lia. }
 apply lin3i20_kinds.rich_tagged. apply next_rich;[exact K|rewrite <-CD;exact F|].
 rewrite Mk,<-CD. exact X.
Qed.
