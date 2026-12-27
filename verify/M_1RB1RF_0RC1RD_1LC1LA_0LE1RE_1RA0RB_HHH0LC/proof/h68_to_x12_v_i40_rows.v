(* 14 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import d0_to_e12_ret d31_to_e16_pi e105_to_e107_skel e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third
 e202_to_i05_turn e221_to_e613_wide e227_to_e335_child e229_to_e302_slope e229_to_e549_four e232_to_e493_land e239_to_e506_start e246_to_h10_exit
 e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e267_to_e581_range e272_to_e317_one e272_to_h69_last e27_to_e28_merge e27_to_e38_up
 e290_to_e549_weight e305_to_e311_small e305_to_e568_ratio e309_factors_to_numbers e30_to_e40_chk e343_to_e695_law e38_to_e579_speed e38_to_e772_index
 e39_to_e365_tight e39_to_w08_pow e409_to_h50_bridge e415_to_h63_point e424_to_e581_prices e437_to_e566_core e448_to_f23_slots e491_to_e706_join
 e499_to_e512_hit e503_to_e538_tests e516_to_e715_compare e522_to_e566_weight e547_to_h17_limit e565_to_exv_law e598_to_e622_money e645_to_x17_dig
 e648_to_x93_return e674_to_i47_put e678_to_e716_rear e687_to_x04_spent e697_to_e698_second e697_to_h22_four e714_to_x04_gap e725_space_to_space
 e734_to_i48_rear e734_to_x03_tape e735_to_xv5_poly e774_to_xf2_cut e83_to_e89_tokj ex6_to_h24_blank ex6u_c_i35_to_x03_v_i35_chain ex6u_to_i31_tower
 f17_to_h93_rows f56_to_xe5_cut h17_to_h17_e595_range h20_to_h30_restart h32_to_x21_row m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Notation earlyPrice := lin3e722_price.earlyPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation rowGap := lin3e566_stream.rowGap.
Local Notation cutFields := lin3i38_kept.cutFields.

Module lin3h101_row.
Import Znumtheory Zpow_facts lin3e11_inv lin3e9_inv lin3e93_sweep lin3e41_tow lin3e20_zone lin3e213_train lin3e288_class lin3e288_reserve lin3e42_fast.
Local Open Scope nat_scope.
Local Notation richToken := lin3e724_tok.richToken.
Local Notation taggedGap := lin3e715_saved.taggedGap.
Local Notation hold := lin3e288_reserve.hold.
Local Opaque lin3e227_relay.balanceAt.
Definition tokenGap (P:nat) (G:N) : Prop := exists z:Z, richToken P z /\ G=Z.to_N z.
Lemma token_tagged P G : tokenGap P G -> taggedGap (Pnx P) G.
Proof.
 intros (z & ((Lo & Hi) & Md) & ->). pose proof (lin3e213_train.four_pos (Pnx P)) as Po.
 split.
 - unfold lin3e714_train.ranged. rewrite Z2N.id by lia. lia.
 - apply Nat2Z.inj. unfold lin3e105_skel.rN. rewrite N_nat_Z,N2Z.inj_mod,Z2N.id by lia. exact Md.
Qed.
Lemma hold_poly (A p L a Y z:Z) :
 (1000000<=A -> 0<=p -> 12*p+4<=4*A -> 3*L=4*A-1 -> 0<=a -> 4*a<=A -> 2048*(A*A)<=Y -> 4*Y<=z<=32*Y ->
  Y<=z-4+4*a-(24*L-9*p-4)-(8*L-3*p-4)<=64*Y)%Z.
Proof.
 intros HA Hp Hn HL Ha Ha2 HY Hz.
 assert (E:(1000000*A<=A*A)%Z) by (apply Z.mul_le_mono_nonneg_r;lia). lia.
Qed.
Lemma hold_between P G a :
 RegA P -> P mod 4=0 -> tokenGap P G -> earlyPrice P a ->
 (p4 (Pnx P)<=Z.of_N (hold P G a)<=64*p4 (Pnx P))%Z.
Proof.
 intros R D (z & (Z0 & _) & ->) (A0 & A1 & _).
 pose proof (proj1 R) as L. pose proof (proj1 L) as Big.
 pose proof (lin3e722_gap.paid_space P ltac:(lia)) as Sp. rewrite (p4_eq P) in Sp.
 pose proof (hold_poly _ _ _ a _ z (lin3e38_sz.A_big _ L) (Nat2Z.is_nonneg P) (lin3e38_sz.n_A _ L) (lin3e38_sz.L_A _ L)
   A0 A1 Sp Z0) as H.
 pose proof (lin3e213_train.four_pos (Pnx P)) as Po.
 unfold lin3e288_reserve.hold,lin3e9_inv.gz,lin3e227_upper.tollL.
 rewrite (Z2N.id z) by lia. rewrite (lin3e38_sz.KR_R P L),(lin3e38_sz.UK_R P L).
 rewrite Z2N.id by lia. lia.
Qed.
Import lin3e221_loop lin3e34_tr lin3e41_fin lin3e525_tick lin3h36_four lin3h41_mass lin3h51_adm lin3h40_route.
Local Notation ladderG := lin3h32_line.ladderG.
Local Notation massG := lin3h32_line.massG.
Local Notation cfL := lin3h32_line.cfL.
Local Notation train_cost := lin3e271_full.train_cost.
Local Notation token := lin3e257_div.token.
Local Notation save := lin3e288_reserve.save.
Section Row.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variables U K : nat.
Hypothesis HR : lin3x17_row.rowRect e W x U K.
Hypothesis Hres : forall y:Z, ((dlam e*y+dkap e) mod 4=3)%Z.
Hypothesis HP4 : dP e mod 4=0.
Local Notation P := (dP e).
Lemma reg_row : RegA P.
Proof. exact (proj1 (proj2 HR)). Qed.
Lemma early_mass u k v : (k<u /\ 3*k<=2*u+2) -> u<=U -> k<=K -> massG e W (cfL (dlam e) u k) v -> earlyPrice P v.
Proof.
 intros KU UU KK M. pose proof HR as (HD & HA & H4 & Hl & HW & Hin & Htest & Hcert).
 destruct (Htest u k v ltac:(lia) UU KK M) as ((Lo & Hi) & _).
 assert (L0:(0<=dlo e)%Z) by (destruct HD as (_ & _ & _ & X & _);exact X).
 pose proof (lin3e288_class.max_width e HD) as MW.
 split;[lia|]. split;[lia|].
 pose proof (lin3ex6u_c_h50_bridge.tag_mass e W x U K HR u k ltac:(lia)) as B.
 assert (E:v=lin3e530_ledger.tagged (dlam e) (dkap e) (x 0) (S u) k).
 { apply (lin3h50_bridge.vL_inj (dlam e) (dkap e));[lia|]. unfold lin3h32_line.massG in M,B. lia. }
 rewrite E. unfold lin3e530_ledger.tagged. replace (S u-1) with u by lia.
 change (lin3e530_ledger.passAt (dlam e) (dkap e) (x 0) u k) with (lin3e573_order.valueAt e (x 0) u k).
 destruct u as [|u'];[lia|].
 rewrite (lin3e665_align.aged_mark e (x 0) u' k HD ltac:(lia)). apply Hres.
Qed.
Lemma ladder_early u : forall rs k,
 ladderG e W u k rs -> (k+length rs<=u /\ 3*(k+length rs)<=2*u+5) -> u<=U -> k+length rs<=S K -> Forall (earlyPrice P) rs.
Proof.
 induction rs as [|a rs IH];intros k L A B C;[constructor|].
 destruct L as [M L]. cbn [length] in A,C.
 constructor;[apply (early_mass u k a);(exact M||lia)|apply (IH (S k));(exact L||lia)].
Qed.
Lemma gaps_tagged rs : Forall (earlyPrice P) rs -> Forall (taggedGap P) (lin3e11_inv.gapsOf P rs).
Proof.
 intro F. unfold lin3e11_inv.gapsOf. rewrite Forall_map. refine (Forall_impl _ _ F).
 intros v (V0 & V1 & V3). pose proof (proj1 reg_row) as L.
 apply (lin3e715_saved.tagged_price P v L HP4);[|exact V3].
 rewrite (lin3e38_sz.AP_R P L). pose proof (lin3e38_sz.L_A P L) as LA. pose proof (lin3e38_sz.n_A P L) as NA.
 pose proof (lin3e38_sz.A_big P L) as AB. lia.
Qed.
Lemma fee_small b c : earlyPrice P b -> earlyPrice P c -> lin3e737_ramp.smallFee P (train_cost P b c).
Proof.
 intros Eb Ec. destruct (lin3e722_place.good_fee P b c reg_row HP4 Eb Ec) as ((Lo & _) & Rs).
 split;[split;[exact Lo|exact (lin3e737_size.small_charge P b c reg_row HP4 Eb Ec)]|exact Rs].
Qed.
Lemma token_gap b c d : earlyPrice P b -> earlyPrice P c -> earlyPrice P d ->
 tokenGap P (Z.to_N (token P d (train_cost P b c))-2)%N.
Proof.
 intros Eb Ec Ed. exists (token P d (train_cost P b c)-2)%Z.
 split;[exact (lin3e724_tok.returned_band P b c d reg_row HP4 Eb Ec Ed)|].
 rewrite Z2N.inj_sub by lia. reflexivity.
Qed.
Lemma word_price G a b : tokenGap P G -> earlyPrice P a -> earlyPrice P b ->
 lin3e723_intro.priceB P (save P G a b) /\ lin3e723_intro.residueB P (save P G a b)=3.
Proof. intros (z & Rz & ->) Ea Eb. exact (lin3e724_save.saved_price P a b z reg_row HP4 Ea Eb Rz). Qed.
End Row.
End lin3h101_row.

Module lin3i41_prices.
Import Znumtheory Zpow_facts lin3e11_inv lin3e9_inv lin3b1_jump lin3e93_sweep lin3e41_tow lin3e20_zone lin3e213_train lin3e288_reserve lin3e42_fast
 lin3e525_tick lin3h24_two.
Local Open Scope nat_scope.
Local Notation rowList := lin3e570_row.rowList.
Local Notation tokenGap := lin3h101_row.tokenGap.
Local Notation hold := lin3e288_reserve.hold.
Local Notation save := lin3e288_reserve.save.
Local Notation ownOf := lin3h24_two.ownOf.
Local Notation sixGap := lin3e525_tick.sixGap.
Local Notation rN := lin3e105_skel.rN.
Local Opaque lin3e227_relay.balanceAt.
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
Local Opaque lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF
 lin3e257_div.token.
Lemma fields_fee d r h : (2<=dlam d)%Z ->
 cutFields d r h 1=(S (thirdDate h/2),sixGap (dP d),
   Some (hold (dP d) (rowGap d r h) (rowPrice d r (thirdDate h))),None).
Proof.
 intro L. unfold lin3i38_kept.cutFields.
 change (lin3i38_kept.riseAt d r ?v ?u 1) with (lin3e257_budget.localNext d (rowIn d r u) v).
 unfold lin3e257_budget.localNext. rewrite (out_price d r _ L). reflexivity.
Qed.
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
Local Transparent lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF
 lin3e257_div.token.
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
Import lin3e221_loop lin3e34_tr lin3e41_fin lin3h36_four lin3h51_adm lin3h40_route.
Local Notation taggedGap := lin3e715_saved.taggedGap.
Local Notation pricesFit := lin3e725_tag.pricesFit.
Local Notation train_cost := lin3e271_full.train_cost.
Local Notation priceA := lin3e722_place.priceA.
Local Notation priceB := lin3e723_intro.priceB.
Local Notation residueB := lin3e723_intro.residueB.
Local Notation feeRange := lin3i42_link.feeRange.
Section Row.
Variable e : ldat.
Variable W : Z.
Variable x : nat -> Z.
Variables U K : nat.
Hypothesis HR : lin3x17_row.rowRect e W x U K.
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
 apply (lin3h101_row.early_mass e W x U K HR Hres HP4 u (u/2));[|exact HU|exact HK|exact (lin3ex6u_c_h50_bridge.price_mass e W x U K HR u)].
 split;[apply Nat.div_lt;lia|pose proof (Nat.Div0.mul_div_le u 2);lia].
Qed.
Lemma list_early u : u<=S U -> u/2<=S K -> Forall (earlyPrice P) (rowList e r u).
Proof.
 intros HU HK. destruct u as [|u];[constructor|].
 destruct u as [|u];[constructor|].
 apply (lin3h101_row.ladder_early e W x U K HR Hres HP4 (S u) _ 0 (lin3ex6u_c_h50_bridge.ladder_list_at e W x U K HR (S u) _ eq_refl)).
 - rewrite list_len. cbn [Nat.add]. pose proof (Nat.Div0.mul_div_le (S (S u)) 2). lia.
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
End lin3i41_prices.

Module lin3h68_price.
Import lin3e27_geo lin3e223_place lin3e302_pure lin3e547_product lin3e549_second lin3e549_curve lin3h15_base lin3h68_root.
Local Open Scope Z_scope.
Definition basePriceL (b:Line) ka := factor (upperP ka) lam2*(muL lam2*(lam2^2*startMassL b ka)).
Lemma base_scale b ka : (6<=ka)%nat -> basePrice ka=seedFactor b*basePriceL b ka.
Proof.
 intro K. unfold basePrice,basePriceL. generalize (mass_scale b ka K).
 generalize (startMass ka) (startMassL b ka). intros s t E. rewrite E. ring.
Qed.
Local Opaque Z.pow.
End lin3h68_price.

Module lin3h70_third.
Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e302_pure lin3e304_many lin3h15_base lin3h68_root lin3e514_deficit lin3e566_weight lin3e566_law
 lin3e598_upper lin3h68_price.
Local Open Scope Z_scope.
Definition thirdBaseL (b:Line) k := childWeight (upstairs k) lam3 (basePriceL b k).
Lemma third_scaleL b k : (6<=k)%nat -> thirdBase k=seedFactor b*thirdBaseL b k.
Proof.
 intro K. unfold thirdBase,thirdBaseL,childWeight. rewrite (base_scale b k K).
 generalize (factor (upstairs k) lam3) (muL lam3) (lam3^3) (seedFactor b) (basePriceL b k). intros. ring.
Qed.
Lemma third_threshold ka :
 threshold ka 2=vL (lamT 2) (kapT ka 2) ((4^Z.of_nat (PL ka 3)-(12*Z.of_nat (PL ka 3)+16))/4+1).
Proof. reflexivity. Qed.
End lin3h70_third.

Module lin3h75_stop.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e41_tow lin3e549_gate lin3e39_inst lin3e271_full lin3e20_zone lin3e514_deficit lin3e223_place lin3e27_geo
 lin3h15_e504_hist lin3e41_fin lin3e538_tests lin3e236_deposit lin3e302_pure lin3e38_lvl lin3e42_fast lin3h32_line lin3e229_hit lin3e580_sound
 lin3e267_law lin3e270_range lin3h36_four lin3h42_nine.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Opaque kap2K lam3 kap3K kapT lamT.
Lemma cf_split l U K : (K<=U)%nat -> cfL l U K*l^Z.of_nat K=muL l^Z.of_nat K*l^Z.of_nat U.
Proof.
 intro H. unfold cfL. replace (Z.of_nat U) with (Z.of_nat (U-K)+Z.of_nat K) by lia.
 rewrite Z.pow_add_r by lia. ring.
Qed.
Lemma corner_top l kp th (c0 Un v cuk cUK:Z) (U K:nat) M4 :
 2<=l -> th=vL l kp (M4+1) -> 0<=Un -> (K<=U)%nat -> cuk<=cUK -> cUK=cfL l U K ->
 priceTest l th (l^Z.of_nat U*Un) K -> vL l kp v=cuk*Un -> v<=M4.
Proof.
 intros L T U0 HK Le E Pt M. subst cUK. unfold priceTest in Pt.
 pose proof (cf_split l U K HK) as S.
 assert (Lp:0<l^Z.of_nat K) by (apply Z.pow_pos_nonneg;lia).
 assert (A:l^Z.of_nat K*(cfL l U K*Un)<l^Z.of_nat K*th).
 { replace (l^Z.of_nat K*(cfL l U K*Un)) with ((cfL l U K*l^Z.of_nat K)*Un) by ring. rewrite S.
   replace (muL l^Z.of_nat K*l^Z.of_nat U*Un) with (muL l^Z.of_nat K*(l^Z.of_nat U*Un)) by ring. exact Pt. }
 apply Z.mul_lt_mono_pos_l in A;[|exact Lp].
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ U0 Le) as B.
 assert (C:vL l kp v<vL l kp (M4+1)) by (rewrite M,<-T;lia).
 unfold vL in C. nia.
Qed.
Lemma alg6 (f1 f2 s c c0:Z) : f1*(f2*(c*c0*s))=c*(f1*(f2*(c0*s))).
Proof. ring. Qed.
Local Open Scope nat_scope.
End lin3h75_stop.

Module lin3h70_link.
Import lin3e27_geo lin3e38_lvl lin3e39_inst lin3e223_place lin3e302_pure lin3e304_many lin3e549_second lin3h15_base lin3h68_root lin3e38_k2
 lin3h68_price.
Local Open Scope Z_scope.
Lemma wt_power u : lin3h22_values.wt u=lam3^Z.of_nat u*(muL lam2*lam2^2).
Proof.
 unfold lin3h22_values.wt. pose proof (mass_powers lam2 u) as H.
 replace (4*u+3-(2*u+1))%nat with (2*u+2)%nat in H by lia. exact H.
Qed.
Lemma second_threshold ka :
 threshold ka 1=vL (lamT 1) (kapT ka 1) ((4^Z.of_nat (PL ka 2)-(12*Z.of_nat (PL ka 2)+16))/4+1).
Proof. reflexivity. Qed.
Local Notation am b ka u := (@lin3h22_values.amountAt b ka u).
Lemma amount_price (b:Line) ka u :
 (7<=ka)%nat -> limitL b ka (lin3e549_bounds.callDate u) ->
 vL lam3 (kap3K ka) (am b ka u)=lam3^Z.of_nat u*basePriceL b ka.
Proof.
 intros K L. rewrite (@lin3ex6u_c_h22_values.amount_value b ka u K L),wt_power.
 unfold basePriceL,startMassL.
 generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due b ka 0%nat)) (factor (upperP ka) lam2)
  (lam3^Z.of_nat u) (muL lam2) (lam2^2). intros. ring.
Qed.
End lin3h70_link.

Module lin3h87_two.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e41_tow lin3e522_tests lin3e40_l3 lin3e39_inst lin3e20_zone lin3e514_deficit lin3e223_place lin3e27_geo
 lin3h15_e504_hist lin3h20_admt lin3h22_values lin3e41_fin lin3e302_pure lin3h32_line lin3e522_land lin3h32_rows.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation threshold := lin3e304_many.threshold.
Local Notation BL ka := (lin3h68_price.basePriceL true ka).
Lemma e2_lam ka : dlam (e2 ka)=lam3.
Proof. cbn [dlam d3K]. rewrite <-lam3_T. reflexivity. Qed.
Lemma e2_kap ka : dkap (e2 ka)=kap3K ka.
Proof. cbn [dkap d3K]. rewrite <-(kap3K_T ka). reflexivity. Qed.
Lemma e2_low ka : dlo (e2 ka)=lin3e40_l3.lo3K ka.
Proof. reflexivity. Qed.
Lemma alg_e (F a b s:Z) : F*(a*(b*s))=F*((a*b)*s).
Proof. ring. Qed.
Lemma base_form ka : BL ka=factor (upperP ka) lam2*((muL lam2*lam2^2)*seed ka).
Proof. unfold lin3h68_price.basePriceL,lin3h68_root.startMassL. apply alg_e. Qed.
Lemma unit_two ka : W2 ka=BL ka.
Proof.
 rewrite base_form. unfold W2. rewrite (lin3h70_link.wt_power 0). change (Z.of_nat 0) with 0. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
Qed.
Lemma mono_vl l kap W vi vk ci ck : 1<l -> 0<=W -> ci<=ck ->
 vL l kap vi=ci*W -> vL l kap vk=ck*W -> vi<=vk.
Proof.
 unfold vL. intros L W0 C A B. assert (ci*W<=ck*W) by (apply Z.mul_le_mono_nonneg_r;assumption).
 apply (proj2 (Z.mul_le_mono_pos_l _ _ (l-1) ltac:(lia))). lia.
Qed.
Lemma top_threshold ka : threshold ka 1=vL lam3 (kap3K ka) (lin3e40_l3.M3K ka+1).
Proof. rewrite lin3h70_link.second_threshold,lam3_T,(kap3K_T ka). reflexivity. Qed.
Lemma e2_next ka : dP (e2 ka)=Pnx (upperP ka).
Proof. reflexivity. Qed.
End lin3h87_two.

Module lin3i40_rows.
Import lin3e83_law Znumtheory Zpow_facts lin3e38_k2 lin3e93_sweep lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e40_l3 lin3e39_inst
 lin3e9_inv lin3e514_deficit lin3e223_place lin3e34_tr lin3e27_geo lin3h15_e504_hist lin3h16_e511_scale lin3h17_e546_gate lin3e525_tick lin3h22_values
 lin3e41_fin lin3e302_pure lin3e38_lvl lin3e15_ucls lin3e39_ncfz lin3h32_band lin3h32_line lin3e581_range lin3e267_class lin3e267_law lin3e270_range
 lin3h41_class lin3h41_mass lin3h32_rows lin3h36_four lin3e549_weight lin3h42_nine lin3h42_four lin3h51_adm lin3i27_rect lin3i34_ten lin3i35_chain.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation gainAt := lin3e555_order.gainAt.
Local Opaque kap2K lam3 kap3K kapT lamT.
Local Notation TBL ka := (lin3h70_third.thirdBaseL true ka).
Local Notation seedL ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Lemma test_alg (m lu lk luk V th:Z) : lu=lk*luk -> 0<lk -> m*luk*V<th -> m*(lu*V)<lk*th.
Proof. intros E P H. subst lu. replace (m*(lk*luk*V)) with (lk*(m*luk*V)) by ring. apply Z.mul_lt_mono_pos_l;assumption. Qed.
Lemma price_gain l th V (U K:nat) : 1<=l -> (K<=U)%nat -> gainAt l U K*V<th -> priceTest l th (l^Z.of_nat U*V) K.
Proof.
 intros L HK H. unfold priceTest. unfold gainAt in H.
 apply (test_alg _ _ _ (l^Z.of_nat (U-K)));[| apply Z.pow_pos_nonneg;lia|exact H].
 rewrite <-Z.pow_add_r by lia. f_equal. lia.
Qed.
Lemma clock_coef ka (m:nat) :
 factor (upstairs ka) lam3*(factor (upperP ka) lam2*(lamT 2^Z.of_nat m*lin3h30_ladder.coefAt 4 1*seedL ka))=
 lamT 2^Z.of_nat m*TBL ka.
Proof.
 unfold lin3h70_third.thirdBaseL,lin3e566_weight.childWeight,lin3h68_price.basePriceL,lin3h68_root.startMassL,lin3h30_ladder.coefAt.
 change (4-1)%nat with 3%nat. rewrite (lin3h70_link.wt_power 3).
 change (Z.of_nat 1) with 1. change (Z.of_nat 3) with 3.
 generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0%nat)) (factor (upstairs ka) lam3) (factor (upperP ka) lam2)
  (lamT 2^Z.of_nat m) (muL lam2) (muL lam3).
 generalize lam3 lam2. intros. ring.
Qed.
Lemma alg_u (cf F ml s:Z) : cf*(F*(ml*s))=F*((cf*ml)*s).
Proof. ring. Qed.
Lemma unit_three ka : W4 ka (lin3h30_ladder.coefAt 4 1)=TBL ka.
Proof.
 unfold W4,lin3h70_third.thirdBaseL,lin3e566_weight.childWeight,lin3h68_price.basePriceL,lin3h68_root.startMassL,lin3h30_ladder.coefAt.
 change (4-1)%nat with 3%nat. rewrite (lin3h70_link.wt_power 3).
 change (Z.of_nat 1) with 1. change (Z.of_nat 3) with 3.
 generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0%nat)) (factor (upstairs ka) lam3) (factor (upperP ka) lam2)
  (muL lam2) (muL lam3).
 generalize lam3 lam2. intros. ring.
Qed.
End lin3i40_rows.

Module lin3i40_toll.
Import lin3e83_law Znumtheory Zpow_facts lin3e221_loop lin3e41_tow lin3h30_ladder lin3e39_inst lin3e20_zone lin3e27_geo lin3h22_values lin3e227_upper
 lin3e41_fin lin3e302_pure lin3e38_lvl lin3e38_sz lin3h32_line lin3h36_four lin3h42_four lin3i27_grow lin3i27_rect lin3i31_slack lin3i31_tower
 lin3i40_rows.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation cfL := lin3h32_line.cfL.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Lemma cf41 l : cfL l 4 1=muL l*l^3.
Proof. unfold cfL. change (Z.of_nat 1) with 1. change (Z.of_nat (4-1)) with 3. rewrite Z.pow_1_r. reflexivity. Qed.
Lemma rowG_kap k j : dkap (rowG k j)=kapT k (S (S (S j))).
Proof. destruct j;reflexivity. Qed.
Import lin3h17_e546_gate.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Opaque lin3h22_values.amountAt.
Lemma base_mass d W (x:nat->Z) U K : rowRect d W x U K -> vL (dlam d) (dkap d) (x 0%nat)=W.
Proof.
 intros (_ & _ & _ & _ & _ & Hin & _). pose proof (Hin 0%nat (Nat.le_0_l _)) as M.
 unfold lin3h32_line.massG in M. rewrite M. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. apply Z.mul_1_l.
Qed.
End lin3i40_toll.

Module lin3i43_rows.
Import lin3e83_law Znumtheory Zpow_facts lin3e9_unit lin3f10_guard lin3e41_tow lin3e549_gate lin3e40_l3 lin3e39_inst lin3e20_zone lin3e27_geo
 lin3e227_upper lin3e41_fin lin3e38_lvl lin3h36_four lin3i27_rect lin3i31_slack lin3i31_tower lin3i40_rows.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation PL := lin3e38_lvl.PL.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
Local Notation rowG ka := (rowT ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)).
Local Opaque lin3h22_values.amountAt lin3e573_order.valueAt.
Lemma rOKn (mg:Z) : 1<=mg<=20 -> lin3f10_guard.rOK mg /\ lin3f10_guard.rOK (mg+1).
Proof. unfold lin3f10_guard.rOK. lia. Qed.
Lemma pl_mod k i : (PL k (S i) mod 4=0)%nat.
Proof.
 change ((Pnx (PL k i)) mod 4=0)%nat. unfold Pnx. generalize (PL k i). intro x.
 replace (4*x+8)%nat with ((x+2)*4)%nat by lia. apply Nat.Div0.mod_mul.
Qed.
Lemma coord2 k a b c : dlam (d3K k a b c)=lamT 1 /\ dkap (d3K k a b c)=kapT k 1 /\ dP (d3K k a b c)=PL k 2.
Proof. split;[reflexivity|split;reflexivity]. Qed.
Lemma coord3 k w : dlam (e4 k w)=lamT 2 /\ dkap (e4 k w)=kapT k 2 /\ dP (e4 k w)=PL k 3.
Proof. split;[reflexivity|split;reflexivity]. Qed.
Lemma coordT k j : dlam (rowG k j)=lamT (S (S (S j))) /\ dkap (rowG k j)=kapT k (S (S (S j))) /\ dP (rowG k j)=PL k (S (S (S (S j)))).
Proof.
 split;[exact (row_lam k lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) j)|].
 split;[exact (lin3i40_toll.rowG_kap k j)|exact (row_size k j)].
Qed.
Lemma coordS0 k : dlam (dscG k 0)=lamT 2 /\ dkap (dscG k 0)=kapT k 2 /\ dP (dscG k 0)=PL k 3.
Proof. exact (coord3 k 0). Qed.
Lemma coordSS k j : dlam (dscG k (S j))=lamT (S (S (S j))) /\ dkap (dscG k (S j))=kapT k (S (S (S j))) /\
 dP (dscG k (S j))=PL k (S (S (S (S j)))).
Proof. exact (coordT k j). Qed.
End lin3i43_rows.

Module lin3i43_slots.
Import Znumtheory Zpow_facts lin3e41_tow lin3e288_reserve lin3e39_inst lin3e271_full lin3e525_tick lin3e38_lvl.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation PL := lin3e38_lvl.PL.
Local Notation save := lin3e288_reserve.save.
Local Notation train_cost := lin3e271_full.train_cost.
Local Notation sixGap := lin3e525_tick.sixGap.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT lin3h22_values.amountAt.
Lemma fields_pair d r h : (2<=dlam d)%Z ->
 cutFields d r h 3=(S (S (thirdDate h/2)),sixGap (dP d),
   Some (train_cost (dP d) (rowPrice d r (S (thirdDate h))) (rowPrice d r (S (S (thirdDate h))))),
   Some (save (dP d) (rowGap d r h) (rowPrice d r (thirdDate h)) (rowPrice d r (S (thirdDate h))))).
Proof.
 intro L.
 change (cutFields d r h 3) with (lin3e257_budget.localNext d (rowIn d r (S (S (thirdDate h)))) (cutFields d r h 2)).
 rewrite (lin3i41_prices.fields_word d r h L). unfold lin3e257_budget.localNext.
 replace (S (thirdDate h/2)) with (S (S (thirdDate h))/2)%nat at 2.
 - rewrite (lin3i41_prices.out_price d r _ L). reflexivity.
 - change (S (S (thirdDate h))) with (2+thirdDate h)%nat.
   replace (2+thirdDate h)%nat with (thirdDate h+1*2)%nat by lia. rewrite Nat.div_add by lia. lia.
Qed.
Lemma coord_res k d i : (7<=k)%nat -> dlam d=lamT i -> dkap d=kapT k i -> forall y,(dlam d*y+dkap d) mod 4=3.
Proof. intros Hk El Ek y. rewrite El,Ek. exact (lin3e735_plain.tier_residue k i (PeanoNat.Nat.lt_le_incl _ _ Hk) y). Qed.
Lemma coord_mod k d i : dP d=PL k (S i) -> (dP d mod 4=0)%nat.
Proof. intro Ep. rewrite Ep. apply lin3i43_rows.pl_mod. Qed.
Lemma coord_lam d i : dlam d=lamT i -> 2<=dlam d.
Proof. intro El. rewrite El. exact (lin3e40_w4.lamT_ge i). Qed.
Import lin3e221_loop lin3h30_ladder lin3h17_e546_gate lin3h22_values lin3e227_upper lin3e41_fin lin3h32_line lin3i27_grow lin3i27_rect lin3i31_tower.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation FE := lin3f27_link.FE.
Local Notation hold := lin3e288_reserve.hold.
Theorem slot_fee k d W (x:nat->Z) U K i h : (7<=k)%nat -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) ->
 rowRect d W x U K -> (9+4*h<=U)%nat -> (4+2*h<=K)%nat ->
 botOKG (dP d) (FE,3%nat) (cutFields d (x 0%nat) h 1) /\
 lin3e105_skel.rN (hold (dP d) (rowGap d (x 0%nat) h) (rowPrice d (x 0%nat) (thirdDate h)))=3%nat.
Proof.
 intros Hk El Ek Ep R HU HK.
 destruct (lin3i41_prices.guard_fee d W x U K R (coord_res k d i Hk El Ek) (coord_mod k d i Ep) h HU HK) as (Fr & Rn).
 split;[|exact Rn].
 rewrite (lin3i41_prices.fields_fee d (x 0%nat) h (coord_lam d i El)). unfold lin3i42_link.botOKG.
 split;[reflexivity|]. split;[discriminate|]. split;[reflexivity|exact Fr].
Qed.
Theorem slot_word k d W (x:nat->Z) U K i h : (7<=k)%nat -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) ->
 rowRect d W x U K -> (10+4*h<=U)%nat -> (5+2*h<=K)%nat ->
 botOKG (dP d) (FE,3%nat) (cutFields d (x 0%nat) h 2).
Proof.
 intros Hk El Ek Ep R HU HK.
 pose proof (lin3i41_prices.guard_word d W x U K R (coord_res k d i Hk El Ek) (coord_mod k d i Ep) h HU HK) as G.
 rewrite (lin3i41_prices.fields_word d (x 0%nat) h (coord_lam d i El)). unfold lin3i42_link.botOKG.
 split;[reflexivity|exact G].
Qed.
Theorem slot_pair k d W (x:nat->Z) U K i h : (7<=k)%nat -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) ->
 rowRect d W x U K -> (11+4*h<=U)%nat -> (5+2*h<=K)%nat ->
 botOKG (dP d) (FE,3%nat) (cutFields d (x 0%nat) h 3).
Proof.
 intros Hk El Ek Ep R HU HK.
 assert (Tk:lin3h101_row.tokenGap (dP d) (rowGap d (x 0%nat) h)).
 { exact (lin3i41_prices.gap_token d W x U K R (coord_res k d i Hk El Ek) (coord_mod k d i Ep) h ltac:(lia) ltac:(lia)). }
 assert (Hh:(S (S (thirdDate h))/2<=K)%nat).
 { unfold thirdDate. replace (S (S (9+4*h))) with (1+(5+2*h)*2)%nat by lia. rewrite Nat.div_add by lia.
   change (1/2)%nat with 0%nat. lia. }
 destruct (lin3i41_prices.guard_pair d W x U K R (coord_res k d i Hk El Ek) (coord_mod k d i Ep) _ (thirdDate h) Tk
   ltac:(unfold thirdDate;lia) ltac:(unfold thirdDate;lia) Hh) as (_ & G).
 rewrite (fields_pair d (x 0%nat) h (coord_lam d i El)). unfold lin3i42_link.botOKG.
 split;[reflexivity|]. split;[reflexivity|exact G].
Qed.
End lin3i43_slots.

Module lin3x12_v_h75_stop.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e221_loop lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e39_inst lin3e20_zone
 lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h22_values lin3e41_fin lin3e236_deposit lin3e302_pure lin3e38_lvl lin3e42_fast
 lin3h32_line lin3h36_four.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Import lin3h42_nine lin3h75_stop.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Lemma third_okP ka w c c1 v v0 : (9<=ka)%nat ->
 c1<=c -> (lin3x34_cap.occThree c) ->
 vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c*seed ka)) ->
 vL (lamT 2) (kapT ka 2) v0=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c1*seed ka)) ->
 lin3e40_w4.lo4K ka<=v0 -> v<=lin3e40_w4.M4K ka ->
 okG (e4 ka w) v.
Proof.
 intros K C01 Dv M M0 Lo Hi. assert (K3:(3<=ka)%nat) by lia.
 pose proof (lin3h36_four.unit_sign ka K) as Sg. pose proof lam4_low as L4.
 assert (B:lin3e40_w4.lo4K ka<=v<=lin3e40_w4.M4K ka).
 { split;[|exact Hi]. revert M M0 Sg. generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka). intros f1 f2 s M M0 Sg.
   assert (A0:v0<=v).
   { apply (vL_le (lamT 2) (kapT ka 2) v0 v c1 c (f1*(f2*s)) ltac:(lia) Sg);[rewrite M0;ring|rewrite M;ring|exact C01]. }
   lia. }
 exact (lin3x34_cap.three_ok ka w c v ltac:(lia) Dv M B).
Qed.
Theorem three_rectP ka w c0 x U3 K3 : (9<=ka)%nat ->
 lin3ex6_open.openReady ka ->
 0<c0 -> (lin3x34_cap.deepUnit c0) -> (K3<=U3)%nat ->
 (forall u, (u<=U3)%nat ->
   vL (lamT 2) (kapT ka 2) (x u)=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(lamT 2^Z.of_nat u*c0*seed ka))) ->
 lin3e40_w4.lo4K ka<=x 0%nat ->
 priceTest (lamT 2) (threshold ka 2) (vL (lamT 2) (kapT ka 2) (x U3)) K3 ->
 rowRect (e4 ka w) (W4 ka c0) x U3 K3.
Proof.
 intros K Lf C0 D0 HK Hx Lo Pt. assert (K3':(3<=ka)%nat) by lia. pose proof lam4_low as L4.
 assert (P4:(4<=PL ka 3)%nat) by (change (PL ka 3) with (Pnx (front3 ka));unfold Pnx;lia).
 assert (Ms:forall c v, massG (e4 ka w) (W4 ka c0) c v ->
   vL (lamT 2) (kapT ka 2) v=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c*c0*seed ka))).
 { intros c v M. unfold massG,W4 in M. cbn [dlam dkap e4 d4K] in M. rewrite M. apply alg4. }
 split;[exact (lin3e40_w4.lvg4_K ka K3')|]. split;[exact (regA_PL ka 3 K3')|]. split;[exact P4|]. split;[exact L4|].
 split.
 { unfold W4. pose proof (lin3h36_four.unit_sign ka K) as Sg. revert Sg.
   generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka). intros f1 f2 s Sg.
   replace (f1*(f2*(c0*s))) with (c0*(f1*(f2*s))) by ring. apply Z.mul_nonneg_nonneg;lia. }
 split.
 { intros u Hu. unfold massG,W4. cbn [dlam dkap e4 d4K]. rewrite (Hx u Hu). symmetry. apply alg4. }
 split.
 { intros u k v Hk Hu Hkk M. apply Ms in M. cbn [dlam e4 d4K] in M.
   pose proof (Hx 0%nat ltac:(lia)) as M0. change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r in M0.
   pose proof (cf_pos (lamT 2) u k L4) as Cp. pose proof (cf_rect (lamT 2) u k U3 K3 L4 ltac:(lia) Hu Hkk HK) as Ch.
   apply (third_okP ka w (cfL (lamT 2) u k*c0) (1*c0) v (x 0%nat) K);[nia|exact (lin3x34_cap.occ_cf c0 u k D0 Hk)|exact M|exact M0|exact Lo|].
   rewrite (Hx U3 (le_n _)),alg6 in Pt. rewrite alg6 in M.
   assert (Un:0<=factor (upstairs ka) lam3*(factor (upperP ka) lam2*(c0*seed ka))).
   { pose proof (lin3h36_four.unit_sign ka K) as Sg. revert Sg.
     generalize (factor (upstairs ka) lam3),(factor (upperP ka) lam2),(seed ka). intros f1 f2 s Sg.
     replace (f1*(f2*(c0*s))) with (c0*(f1*(f2*s))) by ring. apply Z.mul_nonneg_nonneg;lia. }
   exact (corner_top (lamT 2) (kapT ka 2) (threshold ka 2) c0 _ v _ _ U3 K3 (lin3e40_w4.M4K ka) ltac:(lia)
     (lin3h70_third.third_threshold ka) Un HK Ch eq_refl Pt M). }
 intros u k b c d Hk Mb Mc Y0.
 apply Ms in Mb. apply Ms in Mc. cbn [dlam e4 d4K] in Mb,Mc.
 exact (lin3x34_cap.three_hit ka c0 u k b c d ltac:(lia) D0 Hk Mb Mc Y0).
Qed.
End lin3x12_v_h75_stop.

Module lin3x12_v_h87_two.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e221_loop lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e40_l3 lin3e39_inst lin3e20_zone
 lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3h22_values lin3e41_fin lin3e302_pure lin3h32_line lin3e522_land
 lin3h36_four.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K lam3 kap3K kapT lamT.
Local Notation seed ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
Local Notation okG := lin3h32_line.okG.
Lemma two_okP ka c v : (9<=ka)%nat -> lin3x17_row.occurs c ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*seed ka) ->
 lin3e40_l3.lo3K ka<=v<=lin3e40_l3.M3K ka -> okG (e2 ka) v.
Proof.
 intros K Q E Band. assert (K7:(7<=ka)%nat) by lia.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (@lin3x17_row.value_any true ka v c ltac:(lia) E Q Band) as [Land Merge].
 split;[exact Band|]. split;[|exact Merge].
 exact (proj2 (lin3e522_land.upper_land_iff (upstairs ka) _ ltac:(unfold upstairs,Pnx;lia)) Land).
Qed.
End lin3x12_v_h87_two.

Module lin3x12_v_i40_rows.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e93_sweep lin3e41_tow lin3e288_reserve lin3h30_ladder lin3e549_gate lin3e40_l3 lin3e39_inst
 lin3e514_deficit lin3e223_place lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h17_e546_gate lin3e525_tick lin3h22_values lin3e549_weight
 lin3e41_fin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Import lin3e38_lvl lin3e15_ucls lin3h32_band lin3h32_line lin3e581_range lin3e267_class lin3e270_range lin3h41_mass lin3h32_rows lin3h36_four
 lin3h42_nine lin3h42_four.
Local Notation RL := (@lin3h17_e546_gate.rootLimit true).
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation massG := lin3h32_line.massG.
Local Notation priceTest := lin3e549_gate.priceTest.
Local Notation threshold := lin3e304_many.threshold.
Local Opaque kap2K lam3 kap3K kapT lamT.
Local Notation BL ka := (lin3h68_price.basePriceL true ka).
Local Notation seedL ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Local Notation e2 ka := (d3K ka 17 17 0).
Import lin3i40_rows.
Theorem two_rectU ka U K : (9<=ka)%nat ->
 (forall u, (u<=U)%nat -> RL ka (lin3e549_bounds.callDate u)) -> (K<=U)%nat ->
 priceTest lam3 (threshold ka 1) (lam3^Z.of_nat U*BL ka) K ->
 rowRect (e2 ka) (W2 ka) (fun u=>am ka u) U K.
Proof.
 intros K9 Lim HK Pt.
 assert (K7:(7<=ka)%nat) by lia.
 pose proof (lin3i34_ten.two_wide ka 17 17 0 K9) as (HD & HR & H4 & Hl & HW & Hin0 & Htest0 & Hcert).
 pose proof lin3h36_four.lam3_sixteen as L4.
 assert (Min:forall u, (u<=U)%nat -> vL lam3 (kap3K ka) (am ka u)=lam3^Z.of_nat u*BL ka).
 { intros u Hu. exact (lin3h70_link.amount_price true ka u K7 (Lim u Hu)). }
 pose proof (Min 0%nat ltac:(lia)) as M0. change (Z.of_nat 0) with 0 in M0. rewrite Z.pow_0_r,Z.mul_1_l in M0.
 assert (Lo0:lin3e40_l3.lo3K ka<=am ka 0).
 { assert (M:massG (e2 ka) (W2 ka) (cfL (dlam (e2 ka)) 0 0) (am ka 0)).
   { unfold massG. rewrite lin3h87_two.e2_lam,lin3h87_two.e2_kap,M0,lin3h87_two.unit_two. unfold cfL.
     change (Z.of_nat 0) with 0. change (Z.of_nat (0-0)) with 0. rewrite !Z.pow_0_r. ring. }
   destruct (Htest0 0%nat 0%nat _ ltac:(clear;lia) ltac:(clear - L4;lia) ltac:(clear - L4;lia) M) as ((Lo & _) & _).
   rewrite lin3h87_two.e2_low in Lo. exact Lo. }
 split;[exact HD|]. split;[exact HR|]. split;[exact H4|]. split;[exact Hl|]. split;[exact HW|].
 rewrite lin3h87_two.unit_two in HW.
 split.
 { intros u Hu. unfold massG. rewrite lin3h87_two.e2_lam,lin3h87_two.e2_kap,(Min u Hu),lin3h87_two.unit_two. reflexivity. }
 split;[|exact Hcert].
 intros u k v Hk0 Hu Hkk M. assert (Hk:(k<=u)%nat) by (clear - Hk0 L4;lia). unfold massG in M. rewrite lin3h87_two.e2_lam,lin3h87_two.e2_kap,lin3h87_two.unit_two in M.
 assert (Mc:vL lam3 (kap3K ka) v=factor (upperP ka) lam2*((cfL lam3 u k*(muL lam2*lam2^2))*seedL ka)).
 { rewrite M,lin3h87_two.base_form. apply alg_u. }
 apply (lin3x12_v_h87_two.two_okP ka _ v K9 (lin3x17_dig.occurs_form u k Hk0) Mc). split.
 - apply (Z.le_trans _ _ _ Lo0).
   pose proof (cf_pos lam3 u k ltac:(lia)) as Cp.
   apply (lin3h87_two.mono_vl lam3 (kap3K ka) (BL ka) _ _ 1 (cfL lam3 u k) ltac:(lia) HW Cp);[rewrite M0;symmetry;apply Z.mul_1_l|exact M].
 - pose proof (cf_rect lam3 u k U K ltac:(lia) Hk Hu Hkk HK) as Ch.
   exact (lin3h75_stop.corner_top lam3 (kap3K ka) (threshold ka 1) 0 (BL ka) v _ _ U K (lin3e40_l3.M3K ka) ltac:(clear - L4;lia)
     (lin3h87_two.top_threshold ka) HW HK Ch eq_refl Pt M).
Qed.
End lin3x12_v_i40_rows.
