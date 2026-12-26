(* lin3yb1_mslot (stage lin3yb1, by hand): THE SLOT OF THE LINE'S ROOT ROW AT DATE 4m+12+t, t = 0..3, from the root limit up to 4m+11+t alone.
   oddSlot  : t = 1 a full fee and no word, t = 3 the train cost of two early prices and a saved word;
   evenSlot : t = 0 the refund gap and no word, t = 2 the middle fee and a saved word.
   Same proofs as lin3xs6_z_x32_rootp, _x17_rootq, _x14_rootg, _x15_rootz (root_slot), with the facts a contact above AP needs.  No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require Import lin3e512_turn lin3e35_kap lin3e221_loop lin3e223_place lin3e41_tow lin3e20_zone lin3e288_reserve lin3e42_fast lin3h15_e505_step.
From L3 Require lin3e525_tick lin3e257_gate lin3e257_measured lin3e259_index lin3e271_full lin3e38_lvl lin3e39_sz lin3e722_price lin3e735_fee lin3e776_enough lin3exk_root lin3f54_fee lin3h15_e504_hist lin3h17_e512_turn lin3h17_e546_gate lin3h16_e511_scale lin3h18_call lin3h97_link
 lin3h99_price lin3h99_nine lin3i20_kinds lin3i42_link lin3i43_rslot lin3x03_mid lin3x17_rootq lin3x32_rootp lin3xs6_z_x15_rootz lin3xs6_z_x14_rootg lin3xs6_z_x17_rootq lin3xs6_z_x32_rootp lin3xt2_even lin3xt2_read lin3xu3_back lin3xu3_num lin3x10_leanroot lin3e227_upper lin3e774_residue lin3xv7_root lin3f27_link lin3e723_intro lin3e735_fee.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Notation P k := (upperP k).
Local Notation KR := lin3e9_unit.KR.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation p4 := lin3e93_sweep.p4.
Definition oddSlot (p:nat) (a b:option N) : Prop :=
 (exists g,a=Some g /\ b=None /\ lin3xu3_back.fullFee p g /\ lin3e776_enough.enoughSlot p g) \/
 (exists v1 v2 gf,a=Some (lin3e271_full.train_cost p v1 v2) /\ b=Some gf /\ lin3e722_price.earlyPrice p v1 /\ lin3e722_price.earlyPrice p v2 /\ lin3h97_link.pairOK p (lin3e271_full.train_cost p v1 v2) gf /\
   lin3e776_enough.enoughSlot p (lin3e271_full.train_cost p v1 v2)).
Definition evenSlot (p:nat) (G:N) (b:option N) : Prop :=
 (4096<=G)%N /\ (KR p+tollL p<=Z.of_N G)%Z /\ (Z.of_N G<=64*p4 (Pnx p))%Z /\ lin3xt2_read.wordOK p G b.
Section Slot.
Variables (n m:nat).
Local Notation ka := (level n).
Hypothesis K : 7<=ka.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation mk C := (lin3e259_index.markerAt 2 C).
Lemma regA : RegA (P ka). Proof. exact (regA_PL ka 1 ltac:(lia)). Qed.
Lemma mod_four : P ka mod 4=0. Proof. replace (P ka) with ((PK ka+2)*4) by (unfold upperP,Pnx;lia). apply Nat.Div0.mod_mul. Qed.
Lemma early v j c : (forall Q,Q<=c -> RLt ka Q) -> 2<=v -> v<=c -> j=mk v -> lin3e722_price.earlyPrice (P ka) (lin3e257_gate.outR d0 (@lin3h15_e504_hist.due true ka v) j).
Proof. intros H L1 U ->. exact (lin3h99_price.early_gen ka v K L1 (H v U)). Qed.
Lemma refund_tag : (forall Q,Q<=4*m+11 -> RLt ka Q) -> lin3e715_saved.taggedGap (Pnx (P ka)) (@lin3h17_e512_turn.refund true ka (2*m+4)).
Proof.
 intro H. destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & T5).
 pose proof (lin3h99_price.refund_gen ka (2*m+4) regA mod_four (early (2*(2*m+4)+1) (S (2*m+4)) _ H ltac:(lia) ltac:(lia) T1)
   (early (2*(2*m+4)+2) (S (2*m+4)) _ H ltac:(lia) ltac:(lia) T2) (early (2*(2*m+4)+3) (S (S (2*m+4))) _ H ltac:(lia) ltac:(lia) T3)) as Zr.
 pose proof (lin3i20_kinds.rich_tagged _ _ Zr) as T. rewrite N2Z.id in T. exact T.
Qed.
Lemma refund_big : level n<=16*m+43 -> (forall Q,Q<=4*m+11 -> RLt ka Q) -> rich (P ka) (@lin3h17_e512_turn.refund true ka (2*m+4)).
Proof.
 intros HD H. apply (@lin3h18_call.refund_rich true ka (2*m+4) K).
 - change (@lin3h16_e511_scale.spanT true (2*m+4)) with (18+8*(2*m+4)). lia.
 - apply H. lia.
Qed.
Theorem slot_one : level n<=16*m+43 -> (forall Q,Q<=4*m+12 -> RLt ka Q) ->
 exists a b,lin3x03_mid.cutRow n m 1=(mk (4*m+13),lin3e525_tick.sixGap (P ka),a,b) /\ oddSlot (P ka) a b /\ b=None.
Proof.
 intros HD Lim. assert (E:lin3x03_mid.cutRow n m 1=@advance true ka (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true ka (2*m+4)))) by reflexivity.
 rewrite lin3xs6_z_x32_rootp.one_adv in E. rewrite E. clear E.
 assert (H:forall Q,Q<=4*m+11 -> RLt ka Q) by (intros Q HQ;apply Lim;lia).
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & T5).
 pose proof (early (2*((2*m+4)+2)) ((2*m+4)+2) _ Lim ltac:(lia) ltac:(lia) T4) as (X0 & X1 & _).
 pose proof (proj1 regA) as Rg.
 destruct (lin3f54_fee.hold_fee (P ka) _ _ Rg (refund_tag H) X0 X1) as [(Fl & Fu & Fr) Bg].
 pose proof (refund_big HD H) as Rich. pose proof (lin3xu3_num.hold_big (P ka) _ _ Rg Rich X0) as B.
 do 2 eexists. split;[f_equal;f_equal;f_equal;unfold lin3e259_index.markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply (Nat.div_unique _ 2 _ 0);lia|].
 split;[left;eexists;split;[reflexivity|split;[reflexivity|split]]|reflexivity].
 - split;[split;[|exact Fu]|exact Fr]. pose proof (lin3e774_residue.scale_pos (P ka)). nia.
 - exact (lin3exk_root.hold_enough _ _ _ Rg Rich X0).
Qed.
Theorem slot_three : (forall Q,Q<=4*m+14 -> RLt ka Q) ->
 exists a b,lin3x03_mid.cutRow n m 3=(mk (4*m+15),lin3e525_tick.sixGap (P ka),a,b) /\ oddSlot (P ka) a b /\ b<>None.
Proof.
 intro H.
 assert (E:lin3x03_mid.cutRow n m 3=@advance true ka (S (S (2*((2*m+4)+2)))) (@advance true ka (S (2*((2*m+4)+2))) (@advance true ka (2*((2*m+4)+2))
   (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true ka (2*m+4)))))) by reflexivity.
 rewrite lin3x17_rootq.three_adv in E.
 pose proof (proj1 (lin3xs6_z_x17_rootq.root_slot n m K H)) as Sl. rewrite E in Sl|-*. clear E. change (dP d0) with (P ka) in Sl. cbn [lin3i42_link.botOKG] in Sl. destruct Sl as (_ & _ & Pr).
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & T5). destruct (lin3h99_price.tops ((2*m+4)+2)) as (_ & T6 & _).
 pose proof (early (S (2*((2*m+4)+2))) (S ((2*m+4)+2)) _ H ltac:(lia) ltac:(lia) ltac:(rewrite T5;f_equal;lia)) as Pb.
 pose proof (early (S (S (2*((2*m+4)+2)))) (S ((2*m+4)+2)) _ H ltac:(lia) ltac:(lia) ltac:(rewrite T6;f_equal;lia)) as Pc.
 do 2 eexists. split;[f_equal;f_equal;f_equal;unfold lin3e259_index.markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply (Nat.div_unique _ 2 _ 0);lia|].
 split;[right;do 3 eexists;split;[reflexivity|split;[reflexivity|split;[exact Pb|split;[exact Pc|split;[exact Pr|]]]]]|discriminate].
 exact (lin3e776_enough.fee_enough (P ka) _ _ (proj1 regA) (proj1 Pb) (proj1 Pc)).
Qed.
Theorem slot_zero : level n<=16*m+43 -> (forall Q,Q<=4*m+11 -> RLt ka Q) ->
 exists G b,lin3x03_mid.cutRow n m 0=(mk (4*m+12),G,None,b) /\ evenSlot (P ka) G b /\ b=None.
Proof.
 intros HD H. destruct (refund_tag H) as ((A1 & A2) & T1). destruct (lin3x10_leanroot.rich_slot _ _ regA (refund_big HD H)) as (G0 & Rm).
 exists (@lin3h17_e512_turn.refund true ka (2*m+4)),(@None N). split;[|split;[split;[exact G0|split;[lia|split;[exact A2|exact T1]]]|reflexivity]].
 assert (Em:mk (4*m+12)=2*m+4+2) by (unfold lin3e259_index.markerAt;symmetry;apply (Nat.div_unique _ 2 _ 1);lia). rewrite Em. reflexivity.
Qed.
Theorem slot_two : (forall Q,Q<=4*m+13 -> RLt ka Q) ->
 exists G b,lin3x03_mid.cutRow n m 2=(mk (4*m+14),G,None,b) /\ evenSlot (P ka) G b /\ b<>None.
Proof.
 intro H. pose proof (proj1 (lin3xs6_z_x14_rootg.root_slot n m K H)) as Sl. rewrite lin3xs6_z_x14_rootg.root_form in Sl|-*. rewrite (lin3h99_nine.two_adv ka (2*((2*m+4)+2)) (2*(2*m+4)+5) ((2*m+4)+2)) in Sl|-*.
 change (dP d0) with (P ka) in Sl. cbn [lin3i42_link.botOKG] in Sl. destruct Sl as (_ & _ & ((A1 & A2) & T1) & Pb & Ch & Rb).
 destruct (lin3h99_price.tops (2*m+4)) as (T1' & T2 & T3 & T4 & T5).
 pose proof (early (2*(2*m+4)+5) (S ((2*m+4)+2)) _ H ltac:(lia) ltac:(lia) T5) as E5.
 pose proof (lin3xt2_even.middle_big _ _ regA E5) as Mb.
 pose proof (proj1 regA) as Rg. pose proof (lin3e38_sz.KR_R _ Rg) as K1. pose proof (lin3e38_sz.UK_R _ Rg) as U1. pose proof (lin3e38_sz.L_A _ Rg) as L1. pose proof (lin3e38_sz.A_big _ Rg) as Bg. pose proof (lin3e38_sz.n_A _ Rg) as NA.
 do 2 eexists. split;[f_equal;f_equal;f_equal;unfold lin3e259_index.markerAt;rewrite Nat.sub_diag,Nat.add_0_l;apply (Nat.div_unique _ 2 _ 1);lia|].
 split;[|discriminate]. split;[|split;[exact Mb|split;[pose proof (lin3f27_link.p4_nonneg (Pnx (P ka)));lia|exact (conj T1 (conj Pb (conj Ch Rb)))]]].
 assert (T0:(0<=tollL (P ka))%Z) by (unfold lin3e227_upper.tollL;lia). lia.
Qed.
End Slot.
