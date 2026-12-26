From L3 Require lin3e20_zone lin3e223_place lin3e271_full lin3e27_geo lin3e288_reserve lin3e302_pure lin3e34_tr lin3e38_k2 lin3e39_inst lin3e40_l3 lin3e41_fin lin3e41_tow lin3e503_direct lin3e514_deficit lin3e522_exact lin3e525_tick lin3e554_guard lin3e8_arith lin3e93_sweep lin3h15_base lin3h15_e504_hist lin3h16_e511_scale lin3h17_e546_cut lin3h17_e546_gate lin3h22_general lin3h22_rises lin3h22_values lin3h24_two.
From L3 Require Import lin3e8_arith.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3h15_base lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e503_direct lin3e554_guard lin3e40_l3 lin3e41_fin lin3e39_inst lin3e271_full lin3e20_zone lin3e514_deficit lin3e223_place lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h16_e511_scale lin3h17_e546_cut lin3h17_e546_gate lin3e522_exact lin3e525_tick lin3h22_values lin3h22_rises lin3h22_general lin3h24_two.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Definition coefAt (u k:nat) : Z := muL lam3^Z.of_nat k*wt (u-k).
Lemma lam3_four : 4<=lam3.
Proof. pose proof (wt_quad 0) as Q. rewrite (wt_step 0) in Q. pose proof (wt_pos 0). nia. Qed.
Lemma coef_zero u : coefAt u 0=wt u.
Proof. unfold coefAt. replace (u-0)%nat with u by lia. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring. Qed.
Lemma coef_next u k : (k<=u)%nat -> coefAt (S u) (S k)=4*coefAt (S u) k-3*coefAt u k.
Proof.
 intros H. unfold coefAt. replace (S u-S k)%nat with (u-k)%nat by lia. replace (S u-k)%nat with (S (u-k)) by lia.
 rewrite wt_step,Nat2Z.inj_succ,Z.pow_succ_r by lia. unfold muL. ring.
Qed.
Lemma mu_pos k : 1<=muL lam3^Z.of_nat k.
Proof. pose proof lam3_four. assert (0<muL lam3^Z.of_nat k) by (apply Z.pow_pos_nonneg;unfold muL;lia). lia. Qed.
Lemma coef_low u k : wt 0<=coefAt u k.
Proof.
 unfold coefAt. pose proof (mu_pos k). pose proof (wt_mono 0 (u-k) ltac:(lia)). pose proof (wt_pos 0). nia.
Qed.
Lemma wt_add a b : wt (a+b)=lam3^Z.of_nat b*wt a.
Proof.
 induction b as [|b IH].
 - replace (a+0)%nat with a by lia. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. ring.
 - replace (a+S b)%nat with (S (a+b)) by lia. rewrite wt_step,IH,Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Lemma coef_high u k : (k<=u)%nat -> coefAt u k<=wt (u+k).
Proof.
 intros H. unfold coefAt. replace (u+k)%nat with ((u-k)+(k+k))%nat by lia. rewrite wt_add.
 pose proof (wt_pos (u-k)) as W. apply Z.mul_le_mono_nonneg_r;[lia|].
 rewrite Nat2Z.inj_add,Z.pow_add_r,<-Z.pow_mul_l by lia.
 pose proof lam3_four. apply Z.pow_le_mono_l. unfold muL. nia.
Qed.
Lemma coef_div u k : (lam2^2 | coefAt u k).
Proof. unfold coefAt. apply Z.divide_mul_r. apply wt_div. Qed.
Lemma mix_alg l kap F S c1 c0 r a : (l-1)*r+kap=F*(c1*S) -> (l-1)*a+kap=F*(c0*S) ->
 (l-1)*(4*r-3*a)+kap=F*((4*c1-3*c0)*S).
Proof. intros A B. replace ((l-1)*(4*r-3*a)+kap) with (4*((l-1)*r+kap)-3*((l-1)*a+kap)) by ring. rewrite A,B. ring. Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Definition massAt ka (c v:Z) : Prop := vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)).
Local Opaque lam3 wt kap3K kap2K due factor coefAt.
Fixpoint ladder ka (u k:nat) (rs:list Z) : Prop :=
 match rs with
 | [] => True
 | v::t => massAt ka (coefAt u k) v /\ ladder ka u (S k) t
 end.
Lemma mass_mix ka c1 c0 r a : massAt ka c1 r -> massAt ka c0 a -> massAt ka (4*c1-3*c0) (4*r-3*a).
Proof. unfold massAt,vL. apply mix_alg. Qed.
Lemma ladder_tr ka u K0 rs : forall k r, (k+length rs<=S u)%nat -> massAt ka (coefAt (S u) k) r ->
 ladder ka u k rs -> ladder ka (S u) k (trR K0 r (map (gOut K0) rs)).
Proof.
 induction rs as [|a rs IH];intros k r H A L.
 - exact (conj A I).
 - destruct L as [B L].
   change (massAt ka (coefAt (S u) k) r /\ ladder ka (S u) (S k) (trR K0 (gOut K0 a+4*r-K0) (map (gOut K0) rs))).
   split;[exact A|].
   assert (H2:(S k+length rs<=S u)%nat) by (cbn [length] in H;lia).
   apply (IH (S k) _ H2);[|exact L]. rewrite (coef_next u k) by lia.
   replace (gOut K0 a+4*r-K0) with (4*r-3*a) by (unfold gOut;ring).
   exact (mass_mix ka _ _ r a A B).
Qed.
Lemma ladder_new ka u P x rs : (length rs<=S u)%nat -> massAt ka (wt (S u)) x ->
 ladder ka u 0 rs -> ladder ka (S u) 0 (newL P x rs).
Proof. intros H A L. unfold newL. apply ladder_tr;[lia|rewrite coef_zero;exact A|exact L]. Qed.
Lemma ladder_cut ka u rs : forall k, ladder ka u k rs -> ladder ka u k (removelast rs).
Proof.
 induction rs as [|a rs IH];intros k L;[exact I|].
 destruct rs as [|b rs];[exact I|]. change (removelast (a::b::rs)) with (a::removelast (b::rs)).
 destruct L as [A L]. split;[exact A|exact (IH _ L)].
Qed.
Lemma ladder_good ka U u rs : forall k, ladder ka u k rs -> (k+length rs<=S u)%nat -> (u+k+length rs<=S U)%nat ->
 Forall (goodValue ka U) rs.
Proof.
 induction rs as [|a rs IH];intros k L H1 H2;[constructor|].
 cbn [length] in *. destruct L as [A L]. constructor;[|exact (IH _ L ltac:(lia) ltac:(lia))].
 exists (coefAt u k). split;[exact A|]. split;[|exact (coef_div u k)].
 split;[exact (coef_low u k)|]. pose proof (coef_high u k ltac:(lia)). pose proof (wt_mono (u+k) U ltac:(lia)). lia.
Qed.
Lemma newL_length P r rs : length (newL P r rs)=S (length rs).
Proof. unfold newL. generalize r. induction rs as [|a rs IH];intros r0;[reflexivity|]. cbn [map trR length]. rewrite IH. reflexivity. Qed.
Lemma cut_length (l:list Z) : length (removelast l)=(length l-1)%nat.
Proof.
 induction l as [|a l IH];[reflexivity|]. destruct l as [|b l];[reflexivity|].
 change (removelast (a::b::l)) with (a::removelast (b::l)). cbn [length] in *. lia.
Qed.
Lemma good_budgeted ka U r rs :
 (7<=ka<=31)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka (4*U+24) ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 Forall (goodValue ka U) rs -> Forall (goodValue ka U) (newL (upstairs ka) r rs) ->
 budgeted (d3K ka 0 0 0) r rs.
Proof.
 intros K S0 H Hd Frs Fnew.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 assert (V:forall v, goodValue ka U v -> lo3K ka<=v<=M3K ka /\ upper_land (upstairs ka) (Z.to_N v) /\
   merge_test (dP (d3K ka 0 0 0)) (dD0 (d3K ka 0 0 0)) v) by (intros v Gv;exact (value_tests_at ka U v K S0 H Hd Gv)).
 split;[exact (lvg3_T ka ltac:(lia))|]. split;[exact H4|].
 apply (proj2 (test_equiv _ _ _ _ _ H4)). split.
 - eapply Forall_impl;[|exact Frs]. intros v Gv. exact (proj1 (V v Gv)).
 - eapply Forall_impl;[|exact Fnew]. intros v Gv. destruct (V v Gv) as (X & Y & _). exact (conj X Y).
Qed.
Local Opaque hold ownOf keep save train_cost lin3e237_amount.budget3 lin3e504_age.aged lin3e257_exit.exitR.
Theorem quarter_states ka U u rs G t :
 (7<=ka<=31)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka (4*U+24) ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 ladder ka u 0 rs -> (length rs<=S u)%nat -> (u+length rs+4<=U)%nat ->
 readyGap (d3K ka 0 0 0) (rs,G,None,None) ->
 let C:=upstairs ka in
 let x1:=amountAt ka (S u) in let x2:=amountAt ka (S (S u)) in let x3:=amountAt ka (S (S (S u))) in
 let rs1:=newL C x1 rs in let a:=lastPaid C x1 rs in
 let rs2:=removelast (newL C x2 rs1) in let b:=lastPaid C x2 rs1 in
 let rs3:=newL C x3 rs2 in let c:=lastPaid C x3 rs2 in
 exists z1 z2,
  Rise C x1 (lvOf C (rs,G,None,None)::t) z1 /\ Rise C x2 z1 z2 /\
  Rise C x3 z2 (lvOf C (rs3,sixGap C,Some (train_cost C b c),Some (save C G a b))::t) /\
  readyGap (d3K ka 0 0 0) (rs3,sixGap C,Some (train_cost C b c),Some (save C G a b)) /\
  ladder ka (S (S (S u))) 0 rs3 /\ length rs3=S (S (length rs)).
Proof.
 intros K S0 H Hd L Hn HU G0 C x1 x2 x3 rs1 a rs2 b rs3 c.
 assert (K6:(6<=ka)%nat) by lia. assert (K7:(7<=ka)%nat) by lia.
 assert (PL:forall Q, (Q<=4*U+24)%nat -> rootLimit ka Q) by (intros Q HQ;exact (prior_limit ka Q (4*U+24) K6 HQ H)).
 assert (A1:massAt ka (wt (S u)) x1) by exact (amount_value ka (S u) K7 S0 (PL (4*S (S (S u))+3)%nat ltac:(lia))).
 assert (A2:massAt ka (wt (S (S u))) x2) by exact (amount_value ka (S (S u)) K7 S0 (PL (4*S (S (S (S u)))+3)%nat ltac:(lia))).
 assert (A3:massAt ka (wt (S (S (S u)))) x3) by exact (amount_value ka (S (S (S u))) K7 S0 (PL (4*S (S (S (S (S u))))+3)%nat ltac:(lia))).
 assert (L1:ladder ka (S u) 0 rs1) by exact (ladder_new ka u C x1 rs Hn A1 L).
 assert (N1:length rs1=S (length rs)) by apply newL_length.
 assert (L2':ladder ka (S (S u)) 0 (newL C x2 rs1)) by (apply ladder_new;[lia|exact A2|exact L1]).
 assert (N2':length (newL C x2 rs1)=S (S (length rs))) by (rewrite newL_length,N1;reflexivity).
 assert (L2:ladder ka (S (S u)) 0 rs2) by exact (ladder_cut _ _ _ _ L2').
 assert (N2:length rs2=S (length rs)) by (unfold rs2;rewrite cut_length,N2';lia).
 assert (L3:ladder ka (S (S (S u))) 0 rs3) by (apply ladder_new;[lia|exact A3|exact L2]).
 assert (N3:length rs3=S (S (length rs))) by (unfold rs3;rewrite newL_length,N2;reflexivity).
 pose proof (ladder_good ka U u rs 0 L ltac:(lia) ltac:(lia)) as F0.
 pose proof (ladder_good ka U _ rs1 0 L1 ltac:(lia) ltac:(lia)) as F1.
 pose proof (ladder_good ka U _ _ 0 L2' ltac:(lia) ltac:(lia)) as F2'.
 pose proof (ladder_good ka U _ rs2 0 L2 ltac:(lia) ltac:(lia)) as F2.
 pose proof (ladder_good ka U _ rs3 0 L3 ltac:(lia) ltac:(lia)) as F3.
 pose proof (good_budgeted ka U x1 rs K S0 H Hd F0 F1) as B1.
 pose proof (good_budgeted ka U x2 rs1 K S0 H Hd F1 F2') as B2.
 pose proof (good_budgeted ka U x3 rs2 K S0 H Hd F2 F3) as B3.
 pose proof (proj2 (proj2 (value_tests_at ka U _ K S0 H Hd (proj1 (Forall_forall _ _) F2' _ (newL_last C x2 rs1))))) as M.
 set (d:=d3K ka 0 0 0) in *.
 destruct (place_state d x1 rs G None t B1 G0) as (R1 & G1).
 destruct (merge_state d x2 rs1 _ t B2 G1 M) as (R2 & G2).
 destruct (place_state d x3 rs2 _ _ t B3 G2) as (R3 & G3).
 eexists _,_. rewrite (save_keep C G a b),(cost_hold C b c).
 split;[exact R1|]. split;[exact R2|]. split;[exact R3|]. split;[exact G3|]. split;[exact L3|exact N3].
Qed.
End Line.
