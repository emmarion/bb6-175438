From L3 Require lin3b1_jump lin3e105_skel lin3e11_inv lin3e20_zone lin3e213_train lin3e227_upper lin3e257_budget lin3e257_gate lin3e271_full lin3e288_reserve lin3e38_sz lin3e39_sz lin3e41_tow lin3e42_fast lin3e525_tick lin3e530_ledger lin3e551_read lin3e565_pass lin3e565_seed lin3e566_core lin3e566_stream lin3e570_block lin3e570_row lin3e570_slots lin3e594_prefix lin3e715_saved lin3e722_gap lin3e722_place lin3e722_price lin3e723_intro lin3e725_tag lin3e735_fee lin3e737_ramp lin3e93_sweep lin3e9_inv lin3h101_row lin3h24_two lin3h42_rect lin3h50_bridge lin3i38_kept lin3i42_link.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e11_inv.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_inv lin3b1_jump lin3e93_sweep lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3e213_train lin3e288_reserve lin3e42_fast lin3e525_tick lin3h24_two.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
From L3 Require Import lin3h42_rect.
Local Open Scope nat_scope.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation rowList := lin3e570_row.rowList.
Local Notation rowGap := lin3e566_stream.rowGap.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation earlyPrice := lin3e722_price.earlyPrice.
Local Notation taggedGap := lin3e715_saved.taggedGap.
Local Notation tokenGap := lin3h101_row.tokenGap.
Local Notation pricesFit := lin3e725_tag.pricesFit.
Local Notation hold := lin3e288_reserve.hold.
Local Notation save := lin3e288_reserve.save.
Local Notation ownOf := lin3h24_two.ownOf.
Local Notation sixGap := lin3e525_tick.sixGap.
Local Notation train_cost := lin3e271_full.train_cost.
Local Notation priceA := lin3e722_place.priceA.
Local Notation priceB := lin3e723_intro.priceB.
Local Notation residueB := lin3e723_intro.residueB.
Local Notation feeRange := lin3i42_link.feeRange.
Local Notation rN := lin3e105_skel.rN.
Local Open Scope nat_scope.
Lemma half_third h : thirdDate h/2=2*h+4.
Proof.
 symmetry. apply (Nat.div_unique _ 2 _ 1);[lia|unfold thirdDate;lia].
Qed.
Lemma half_third1 h : S (thirdDate h)/2=S (thirdDate h/2).
Proof.
 rewrite half_third. symmetry. apply (Nat.div_unique _ 2 _ 0);[lia|unfold thirdDate;lia].
Qed.
Lemma list_len d r u : length (rowList d r u)=u/2.
Proof. unfold lin3e570_row.rowList,lin3e530_ledger.ledger. rewrite length_map,length_seq. reflexivity. Qed.
Lemma out_price d r u : (2<=dlam d)%Z -> lin3e257_gate.outR d (rowIn d r u) (u/2)=rowPrice d r u.
Proof. intro L. pose proof (proj2 (lin3e570_row.price_position d r u L)) as E. rewrite list_len in E. exact E. Qed.
Lemma fields_none d r h : cutFields d r h 0=(thirdDate h/2,rowGap d r h,None,None).
Proof. reflexivity. Qed.
Local Opaque L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token.
Lemma fields_fee d r h : (2<=dlam d)%Z ->
 cutFields d r h 1=(S (thirdDate h/2),sixGap (dP d),
   Some (hold (dP d) (rowGap d r h) (rowPrice d r (thirdDate h))),None).
Proof.
 intro L. unfold lin3i38_kept.cutFields.
 change (lin3i38_kept.riseAt d r ?v ?u 1) with (lin3e257_budget.localNext d (rowIn d r u) v).
 unfold lin3e257_budget.localNext. rewrite (out_price d r _ L). reflexivity.
Qed.
Local Transparent L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token.
Local Opaque L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token.
Lemma fields_word d r h : (2<=dlam d)%Z ->
 cutFields d r h 2=(S (thirdDate h/2),ownOf (dP d) (rowPrice d r (S (thirdDate h))),None,
   Some (save (dP d) (rowGap d r h) (rowPrice d r (thirdDate h)) (rowPrice d r (S (thirdDate h))))).
Proof.
 intro L. unfold lin3i38_kept.cutFields.
 change (lin3i38_kept.riseAt d r ?v ?u 2)
   with (lin3e257_budget.localNext d (rowIn d r (S u)) (lin3e257_budget.localNext d (rowIn d r u) v)).
 unfold lin3e257_budget.localNext at 2. rewrite (out_price d r _ L).
 unfold lin3e257_budget.localNext. rewrite <-half_third1,(out_price d r _ L). reflexivity.
Qed.
Local Transparent L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token.
Lemma hold_three P G a : RegA P -> P mod 4=0 -> tokenGap P G -> earlyPrice P a -> rN (hold P G a)=3.
Proof.
 intros R D (z & (Z0 & Zm) & ->) (A0 & A1 & _).
 pose proof (proj1 R) as L. pose proof (proj1 L) as Big.
 pose proof (lin3e722_gap.paid_space P ltac:(lia)) as Sp. rewrite (p4_eq P) in Sp.
 pose proof (lin3h101_row.hold_poly _ _ _ a _ z (lin3e38_sz.A_big _ L) (Nat2Z.is_nonneg P) (lin3e38_sz.n_A _ L) (lin3e38_sz.L_A _ L)
   A0 A1 Sp Z0) as H.
 pose proof (lin3e213_train.four_pos (Pnx P)) as Po.
 apply Nat2Z.inj. unfold lin3e105_skel.rN. rewrite N_nat_Z,N2Z.inj_mod.
 unfold lin3e288_reserve.hold,lin3e9_inv.gz,lin3e227_upper.tollL.
 rewrite (Z2N.id z) by lia. rewrite (lin3e38_sz.KR_R P L),(lin3e38_sz.UK_R P L).
 rewrite Z2N.id by lia. change (Z.of_N 4) with 4%Z. change (Z.of_nat 3) with 3%Z.
 set (Lz:=Z.of_N (lin3b1_jump.LpN P)) in *. set (p:=Z.of_nat P) in *. clearbody Lz p. clear - Zm. lia.
Qed.
Definition noneRow (d:ldat) (r:Z) (h:nat) (z:list lev) : Prop :=
 lin3e551_read.visible z=(thirdDate h/2,rowGap d r h,None,None) /\
 taggedGap (Pnx (dP d)) (rowGap d r h) /\ tokenGap (dP d) (rowGap d r h) /\
 pricesFit d r (thirdDate h) (thirdDate h/2).
Definition feeRow (d:ldat) (r:Z) (h:nat) (z:list lev) : Prop :=
 let y:=hold (dP d) (rowGap d r h) (rowPrice d r (thirdDate h)) in
 lin3e551_read.visible z=(S (thirdDate h/2),sixGap (dP d),Some y,None) /\
 feeRange (dP d) y /\ rN y=3 /\
 pricesFit d r (thirdDate h+1) ((thirdDate h+1)/2).
Definition wordRow (d:ldat) (r:Z) (h:nat) (z:list lev) : Prop :=
 let G:=ownOf (dP d) (rowPrice d r (S (thirdDate h))) in
 let g:=save (dP d) (rowGap d r h) (rowPrice d r (thirdDate h)) (rowPrice d r (S (thirdDate h))) in
 lin3e551_read.visible z=(S (thirdDate h/2),G,None,Some g) /\
 dP d mod 4=0 /\ priceA (dP d) G /\ priceB (dP d) g /\ lin3e39_sz.ChSz (dP d) /\ residueB (dP d) g=3 /\
 pricesFit d r (thirdDate h+2) ((thirdDate h+2)/2).
Section Row.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variables U K : nat.
Hypothesis HR : lin3h42_rect.rowRect e W x U K.
Hypothesis Hres : forall y:Z, ((dlam e*y+dkap e) mod 4=3)%Z.
Hypothesis HP4 : dP e mod 4=0.
Local Notation P := (dP e).
Local Notation r := (x 0).
Lemma reg_row : RegA P.
Proof. exact (proj1 (proj2 HR)). Qed.
Lemma lam_two : (2<=dlam e)%Z.
Proof. destruct HR as (_ & _ & _ & Hl & _). lia. Qed.
Theorem rect_early u : 1<=u -> u<=U -> u/2<=K -> earlyPrice P (rowPrice e r u).
Proof.
 intros H1 HU HK.
 apply (lin3h101_row.early_mass e W x U K HR Hres HP4 u (u/2));[|exact HU|exact HK|exact (lin3h50_bridge.price_mass e W x U K HR u)].
 apply Nat.div_lt;lia.
Qed.
Lemma list_early u : u<=S U -> u/2<=S K -> Forall (earlyPrice P) (rowList e r u).
Proof.
 intros HU HK. destruct u as [|u];[constructor|].
 destruct u as [|u];[constructor|].
 apply (lin3h101_row.ladder_early e W x U K HR Hres HP4 (S u) _ 0 (lin3h50_bridge.ladder_list_at e W x U K HR (S u) _ eq_refl)).
 - rewrite list_len. cbn [Nat.add]. pose proof (Nat.Div0.div_le_upper_bound (S (S u)) 2 (S u)). lia.
 - lia.
 - rewrite list_len. exact HK.
Qed.
Theorem rect_fit u : u<=S U -> u/2<=S K -> pricesFit e r u (u/2).
Proof.
 intros HU HK. unfold lin3e725_tag.pricesFit,lin3e594_prefix.passGaps,lin3e594_prefix.saved.
 change (lin3e530_ledger.ledger (dlam e) (dkap e) r u (u/2)) with (rowList e r u).
 split;[unfold lin3e11_inv.gapsOf;rewrite length_map;apply list_len|].
 exact (lin3h101_row.gaps_tagged e W x U K HR HP4 _ (list_early u HU HK)).
Qed.
Theorem gap_token h : 8+4*h<=U -> 4+2*h<=K -> tokenGap P (rowGap e r h).
Proof.
 intros HU HK. rewrite <-(lin3e570_block.kept_gap e r h lam_two).
 unfold lin3e570_slots.keptAt,lin3e570_slots.feeAt,lin3e565_pass.returnGap,lin3e566_core.localDate.
 assert (D6:(S (5+4*h))/2<=K) by (rewrite <-(Nat.div_unique (S (5+4*h)) 2 (2*h+3) 0) by lia;lia).
 assert (D7:(S (S (5+4*h)))/2<=K) by (rewrite <-(Nat.div_unique (S (S (5+4*h))) 2 (2*h+3) 1) by lia;lia).
 assert (D8:(5+4*h+3)/2<=K) by (rewrite <-(Nat.div_unique (5+4*h+3) 2 (2*h+4) 0) by lia;lia).
 apply (lin3h101_row.token_gap e W x U K HR HP4);apply rect_early;(exact D6||exact D7||exact D8||lia).
Qed.
Theorem guard_none h : 8+4*h<=U -> 4+2*h<=K -> taggedGap (Pnx P) (rowGap e r h).
Proof. intros HU HK. exact (lin3h101_row.token_tagged P _ (gap_token h HU HK)). Qed.
Lemma early_third h : 9+4*h<=U -> 4+2*h<=K -> earlyPrice P (rowPrice e r (thirdDate h)).
Proof.
 intros HU HK. apply rect_early;[unfold thirdDate;lia|unfold thirdDate;lia|rewrite half_third;lia].
Qed.
Lemma early_third1 h : 10+4*h<=U -> 5+2*h<=K -> earlyPrice P (rowPrice e r (S (thirdDate h))).
Proof.
 intros HU HK. apply rect_early;[lia|unfold thirdDate;lia|rewrite half_third1,half_third;lia].
Qed.
Theorem guard_fee h : 9+4*h<=U -> 4+2*h<=K ->
 let y:=hold P (rowGap e r h) (rowPrice e r (thirdDate h)) in
 feeRange P y /\ rN y=3.
Proof.
 intros HU HK y.
 pose proof (gap_token h ltac:(lia) HK) as Tk. pose proof (early_third h HU HK) as Ea.
 split;[|exact (hold_three P _ _ reg_row HP4 Tk Ea)].
 pose proof (lin3h101_row.hold_between P _ _ reg_row HP4 Tk Ea) as [Lo Hi].
 assert (Mono:(p4 P<=p4 (Pnx P))%Z) by (rewrite !p4_eq;apply Z.pow_le_mono_r;unfold Pnx;lia).
 unfold lin3i42_link.feeRange. fold y in Lo,Hi. lia.
Qed.
Theorem guard_word h : 10+4*h<=U -> 5+2*h<=K ->
 let G:=ownOf P (rowPrice e r (S (thirdDate h))) in
 let g:=save P (rowGap e r h) (rowPrice e r (thirdDate h)) (rowPrice e r (S (thirdDate h))) in
 P mod 4=0 /\ priceA P G /\ priceB P g /\ lin3e39_sz.ChSz P /\ residueB P g=3.
Proof.
 intros HU HK G g.
 pose proof (gap_token h ltac:(lia) ltac:(lia)) as Tk. pose proof (early_third h ltac:(lia) ltac:(lia)) as Ea.
 pose proof (early_third1 h HU HK) as Eb.
 destruct (lin3h101_row.word_price e W x U K HR HP4 _ _ _ Tk Ea Eb) as (Wp & Wr).
 split;[exact HP4|]. split;[exact (lin3e735_fee.middle_price P _ reg_row HP4 Eb)|].
 split;[exact Wp|]. split;[exact (proj1 (proj2 reg_row))|exact Wr].
Qed.
Theorem guard_pair G u : tokenGap P G -> 1<=u -> S (S u)<=U -> (S (S u))/2<=K ->
 let y:=train_cost P (rowPrice e r (S u)) (rowPrice e r (S (S u))) in
 let g:=save P G (rowPrice e r u) (rowPrice e r (S u)) in
 lin3e737_ramp.smallFee P y /\ priceA P y /\ priceB P g /\ lin3e39_sz.ChSz P /\ residueB P g=3.
Proof.
 intros Tk H1 HU HK y g.
 assert (D0:u/2<=K) by (apply (Nat.le_trans _ ((S (S u))/2));[apply Nat.Div0.div_le_mono;lia|exact HK]).
 assert (D1:S u/2<=K) by (apply (Nat.le_trans _ ((S (S u))/2));[apply Nat.Div0.div_le_mono;lia|exact HK]).
 pose proof (rect_early u H1 ltac:(lia) D0) as Ea. pose proof (rect_early (S u) ltac:(lia) ltac:(lia) D1) as Eb.
 pose proof (rect_early (S (S u)) ltac:(lia) HU HK) as Ec.
 destruct (lin3h101_row.word_price e W x U K HR HP4 _ _ _ Tk Ea Eb) as (Wp & Wr).
 split;[exact (lin3h101_row.fee_small e W x U K HR HP4 _ _ Eb Ec)|].
 split;[exact (lin3e722_place.good_fee P _ _ reg_row HP4 Eb Ec)|].
 split;[exact Wp|]. split;[exact (proj1 (proj2 reg_row))|exact Wr].
Qed.
Theorem kept_token h : h+3<=U -> (h+3)/2<=K -> tokenGap P (lin3e570_slots.keptAt e r h).
Proof.
 intros HU HK. unfold lin3e570_slots.keptAt,lin3e570_slots.feeAt,lin3e565_pass.returnGap.
 assert (D1:S h/2<=K) by (apply (Nat.le_trans _ ((h+3)/2));[apply Nat.Div0.div_le_mono;lia|exact HK]).
 assert (D2:S (S h)/2<=K) by (apply (Nat.le_trans _ ((h+3)/2));[apply Nat.Div0.div_le_mono;lia|exact HK]).
 apply (lin3h101_row.token_gap e W x U K HR HP4);apply rect_early;(exact D1||exact D2||exact HK||lia).
Qed.
End Row.
