From L3 Require lin3e20_zone lin3e221_loop lin3e27_geo lin3e302_pure lin3e305_room lin3e309_factors lin3e318_three lin3e38_lvl lin3e39_inst lin3e40_w4 lin3e40_x lin3e41_fin lin3e41_tow lin3e555_order lin3e565_seed lin3e570_ready lin3e570_row lin3e573_order lin3e714_train lin3e9_unit lin3f27_link lin3h22_values lin3h30_ladder lin3h32_line lin3h32_rows lin3h36_four lin3h42_rect lin3h68_price lin3h70_third lin3h87_block lin3i27_grow lin3i27_rect lin3i31_tower lin3i37_inst lin3i37_row lin3i38_kept lin3i40_inst lin3i40_rows lin3i40_toll lin3i41_prices lin3i42_link lin3i43_rows lin3i43_slots lin3w07_sharp lin3w08_guard lin3w08_lean lin3w08_marks lin3w08_pow lin3w08_rows lin3w08_tower lin3w09_rows17.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3e221_loop lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e20_zone lin3e302_pure lin3e27_geo lin3h22_values lin3e41_fin.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
From L3 Require Import lin3e302_pure lin3e38_lvl lin3h32_line.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3h32_rows lin3h36_four lin3h42_rect lin3i27_grow lin3i27_rect lin3i31_tower lin3i40_rows lin3i40_toll.
Local Open Scope Z_scope.
Local Notation rowRect := lin3h42_rect.rowRect.
Local Notation cfL := lin3h32_line.cfL.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation gainAt := lin3e555_order.gainAt.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation BL k := (lin3h68_price.basePriceL true k).
Local Notation TBL k := (lin3h70_third.thirdBaseL true k).
Local Notation PL := lin3e38_lvl.PL.
Local Notation W5 k := (factor (dP (e4 k 0)) (lamT 2)*(cfL (lamT 2) 4 1*W4 k (lin3h30_ladder.coefAt 4 1))).
Local Notation WG k := (WT k 2 lin3e40_x.ucf3A (k+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat) (W5 k)).
From L3 Require Import lin3w08_rows lin3w08_marks lin3w08_guard.
Local Notation ka := (level 13).
Local Notation d2 := (d3K (level 13) 25 25 0).
Local Notation ds := (dscG (level 13)).
Local Notation bT := (lin3i27_grow.baseT 13 d2 ds).
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation APz := lin3e9_unit.AP.
Local Notation xs j := (childClock (lin3i27_grow.lowD d2 ds j) (lin3i27_grow.lowR 13 d2 ds j)).
Local Notation h17 := (4096*52+2386)%nat.
Local Notation g6 := (4*h17+18)%nat.
Local Notation g5 := (4*g6+99)%nat.
Local Notation g4 := (4*g5+1455)%nat.
Local Notation g3 := (4*g4+(4096*5+2627))%nat.
Local Notation g2x := (4*g3+(4096*90+1711))%nat.
Local Notation m17 := (4*S g2x+(4096*1458+3571))%nat.
Local Notation u2 := (thirdDate (S g2x)).
Local Notation ul := (8+4*S g2x)%nat.
Local Notation uf j := (thirdDate (Hf j)+qf j)%nat.
Local Notation cutFields := lin3i38_kept.cutFields.
Local Notation botOKG := lin3i42_link.botOKG.
Local Notation rowGuardG := lin3i42_link.rowGuardG.
Local Notation rowFrontG := lin3i42_link.rowFrontG.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Opaque lin3h22_values.amountAt lamT Z.pow.
Lemma five_alg (g k c w t:Z) : t=c -> 5*(g*k)<=(2*(16336*c))*w -> (5*g)*k<=16336*t*(2*w).
Proof. intros ->. intro H. replace (5*g*k) with (5*(g*k)) by ring. replace (16336*c*(2*w)) with (2*(16336*c)*w) by ring. exact H. Qed.
Lemma number_five : (5*(muL (lamT 1)^442088156*lamT 1^442088156))*lin3h87_block.KHI2 17<=16336*((lamT 1-1)*68719476736)*(2*2^131712330407).
Proof.
 assert (P:0<=2*(16336*((lam3-1)*68719476736))) by (vm_compute;discriminate).
 assert (N5:0<=5) by discriminate.
 apply (five_alg _ _ ((lam3-1)*68719476736));[rewrite lam3_T;reflexivity|].
 apply (lin3w08_pow.le_bounds _ _ (lin3w08_pow.mulU (lin3w08_pow.upN (5,0)) (lin3w08_pow.gainU 1 442088156 442088156 (lin3h87_block.KHI2 17)))
   (lin3w08_pow.mulD (lin3w08_pow.dnN (2*(16336*((lam3-1)*68719476736)),0)) (1,131712330407))).
 - refine (lin3w08_pow.mulU_ok _ _ _ _ N5 _ (lin3w08_pow.UB_const 5 N5) (lin3w08_pow.gainU_ok _ _ _ _ lin3w08_lean.khi_pos)).
   exact (Z.mul_nonneg_nonneg _ _ (Z.mul_nonneg_nonneg _ _ (Z.pow_nonneg _ _ (mu_nn 1)) (Z.pow_nonneg _ _ (lam_nn 1))) lin3w08_lean.khi_pos).
 - exact (lin3w08_pow.mulD_ok _ _ _ _ (lin3w08_pow.LB_const _ P) (lin3w08_pow.LB_two 131712330407 ltac:(discriminate))).
 - vm_compute. reflexivity.
Qed.
Theorem line_five k a b c r u : (7<=k)%nat -> 0<=r -> vL lam3 (kap3K k) r=BL k ->
 (5*gainAt lam3 u (u/2))*lin3h87_block.KHI2 k<=16336*((lam3-1)*68719476736)*(2*lin3e309_factors.base_power k) ->
 5*rowPrice (d3K k a b c) r u<=2*4^Z.of_nat (dP (d3K k a b c)).
Proof.
 intros K R0 E N. pose proof lin3h36_four.lam3_sixteen as L3.
 pose proof (lin3w08_lean.price_eq k a b c r u E) as Pe. pose proof (lin3w08_lean.kap_small k r K R0 E) as [Kp _].
 refine (lin3w08_lean.under_alg (5*gainAt lam3 u (u/2)) (BL k) (lin3h87_block.KHI2 k) (lin3h87_block.unit2 k) (2*lin3e309_factors.base_power k) lam3 (5*kap3K k) _ _
   (lin3h87_block.unit2_nonneg k) _ _ _ _ _ _ N).
 - apply Z.mul_nonneg_nonneg;[discriminate|exact (gain_nn lam3 _ _ ltac:(clear - L3;lia))].
 - rewrite (lin3w08_lean.power_unit k a b c). ring.
 - rewrite (lin3w08_lean.regular_line k K). exact (proj2 (lin3h87_block.base_bracket k ltac:(clear - K;lia) (lin3w07_sharp.base_big k K))).
 - clear - Kp. lia.
 - clear - L3. lia.
 - rewrite <-Z.mul_assoc,<-Pe. ring.
Qed.
Theorem lean_five : 5*rowPrice d2 (am ka 0) ul<=2*4^Z.of_nat (dP d2).
Proof.
 apply (line_five 17 25 25 0 (am ka 0) ul ltac:(clear;lia) lin3w08_lean.amount_nn lin3w08_lean.base_seventeen).
 rewrite lin3w08_lean.gain_lean3,lin3w08_lean.power17,lam3_T. exact number_five.
Qed.
Theorem cut_two u mu mg fr lo hi : u=u2 -> mu=S m17 -> 1<=mg<=20 -> (Pnx (dP d2)+39<=lo)%nat ->
 (hi+lin3f27_link.rowGrow d2 (am ka 0) u mu+3<=lin3e714_train.limit (dP d2))%nat ->
 rowGuardG mg d2 (am ka 0) u mu (cutFields d2 (am ka 0) (S g2x) 0) (fr,3%nat) lo hi.
Proof.
 intros -> -> Mg Lo Hi. destruct (lin3i43_rows.coord2 ka 25 25 0) as (El & Ek & Ep).
 pose proof (lin3i37_row.rect_viable _ _ _ _ _ rect_two17d) as Vi.
 pose proof base_two17 as B. rewrite lam3_T,(kap3K_T ka) in B.
 pose proof first_two as G. unfold lin3e305_room.row_scale in G. rewrite lam3_T in G.
 assert (Pos:valueAt d2 (am ka 0) (S m17-1) 0<=APz (dP d2)).
 { assert (Es:forall n:nat,(S n-1)%nat=n) by (clear;intro n;lia). rewrite Es. exact under_two. }
 assert (Dh2:(dh d2<=40)%nat) by (clear;change (dh d2) with (level 13+7)%nat;unfold level;lia).
 refine (lean_cut ka d2 (W2 ka) (fun u=>am ka u) (7+4*S g2x) (3+2*S g2x) (S g2x) 1 (S m17) (2+2*S g2x) (BL ka) mg fr lo hi
   K7 _ El Ek Ep rect_two17d (lin3e318_three.middle_rapid ka 25 25 0 _) (lin3i37_inst.lined_d3 ka 25 25 0 K7) lin3w09_rows17.compatible17 Dh2 _ (le_n _) (le_n _)
   lin3w08_lean.lean_pos lean_five toll_two17 _ Pos _ B G _ Mg Lo Hi).
 - clear. unfold level. lia.
 - clear. unfold level. lia.
 - clear. unfold thirdDate. lia.
 - clear. unfold thirdDate. lia.
 - rewrite (half_of u2 (4+2*S g2x) ltac:(clear;unfold thirdDate;lia)). clear. lia.
 - clear. unfold thirdDate,level. lia.
Qed.
Lemma row_facts j : (j<=4)%nat ->
 (uf j<Mf j)%nat /\ (100<=uf j)%nat /\ (2*(8*ka+64+8*(S (S j)))<=uf j)%nat /\ (jT j+2<=uf j/2)%nat /\ (uf j/2<=S (5+2*Hf j))%nat.
Proof.
 intro J. assert (F:(uf j<Mf j)%nat /\ (1000<=Hf j)%nat /\ (qf j<=3)%nat).
 { do 5 (destruct j as [|j];[clear;unfold Mf,Hf,qf,thirdDate;lia|]). exfalso. clear - J. lia. }
 destruct F as (A & B & C). destruct (half_row j J) as [D _].
 split;[exact A|]. split;[unfold thirdDate;clear - B;lia|]. split;[unfold thirdDate,level;clear - B J;lia|].
 split;[unfold jT;clear - D;lia|].
 apply (Nat.le_trans _ ((0+(6+2*Hf j)*2)/2));[apply Nat.Div0.div_le_mono;unfold thirdDate;clear - C;lia|]. rewrite Nat.div_add by discriminate. clear. change (0/2)%nat with 0%nat. lia.
Qed.
Lemma slot_any k d W (x:nat->Z) U K i h q : (7<=k)%nat -> dlam d=lamT i -> dkap d=kapT k i -> dP d=PL k (S i) ->
 rowRect d W x U K -> q=0%nat \/ q=3%nat -> (8+4*h+q<=U)%nat -> (5+2*h<=K)%nat ->
 botOKG (dP d) (FE,3%nat) (cutFields d (x 0%nat) h q).
Proof.
 intros Hk El Ek Ep R Q HU HK. destruct Q as [Q|Q];subst q.
 - rewrite lin3i41_prices.fields_none. split;[|exact I].
   exact (lin3i41_prices.guard_none d W x U K R (lin3i43_slots.coord_res k d i Hk El Ek) (lin3i43_slots.coord_mod k d i Ep) h ltac:(lia) ltac:(lia)).
 - exact (lin3i43_slots.slot_pair k d W x U K i h Hk El Ek Ep R ltac:(lia) HK).
Qed.
Lemma quota j : (j<=4)%nat -> qf j=0%nat \/ qf j=3%nat.
Proof. intro J. do 5 (destruct j as [|j];[cbn;auto|]). exfalso. clear - J. lia. Qed.
Lemma cut_gen j W U K V mg fr lo hi : (j<=4)%nat ->
 dlam (ds j)=lamT (S (S j)) -> dkap (ds j)=kapT ka (S (S j)) -> dP (ds j)=PL ka (S (S (S j))) ->
 rowRect (ds j) W (xs j) U K -> (8+4*Hf j+qf j<=U)%nat -> (5+2*Hf j<=K)%nat -> vL (lamT (S (S j))) (kapT ka (S (S j))) (xs j 0%nat)=V ->
 16*(lamT (S (S j))*4^Z.of_nat (PL ka (S (S (S j)))))<=gainAt (lamT (S (S j))) (uf j) (jT j)*V ->
 1<=mg<=20 -> (Pnx (dP (ds j))+39<=lo)%nat ->
 (hi+lin3f27_link.rowGrow (ds j) (bT j) (uf j) (Mf j)+3<=lin3e714_train.limit (dP (ds j)))%nat ->
 rowGuardG mg (ds j) (bT j) (uf j) (Mf j) (cutFields (ds j) (bT j) (Hf j) (qf j)) (fr,3%nat) lo hi.
Proof.
 intros J El Ek Ep R HU HK EV G Mg Lo Hi.
 destruct (lin3w09_rows17.facts17 j ltac:(clear - J;lia)) as (_ & Ra & Li & Co & Dh).
 destruct (row_facts j J) as (A1 & A2 & A3 & A4 & A5).
 pose proof (tolls17 j J) as Tl. pose proof (under_rows j J) as Pos.
 rewrite (lin3i27_grow.baseT_low 13 d2 ds j) in Tl,Pos,Hi |- *.
 pose proof (slot_any ka (ds j) W (xs j) U K (S (S j)) (Hf j) (qf j) K7 El Ek Ep R (quota j J) HU HK) as Bg.
 refine (proj1 (lin3i43_rows.coord_guard ka (ds j) W (xs j) U K (S (S j)) (uf j) (Mf j) (jT j) V mg _ fr lo hi
   K7 _ El Ek Ep R Ra Li Co Dh A2 Tl _ _ A1 Pos A4 EV G A3 Mg Bg Lo Hi)).
 - clear - J. unfold level. lia.
 - unfold thirdDate. clear - HU. lia.
 - clear - A5 HK. lia.
Qed.
Lemma cut_tower i mg fr lo hi : (i<=3)%nat ->
 16*(lamT (S (S (S i)))*4^Z.of_nat (PL ka (S (S (S (S i))))))<=gainAt (lamT (S (S (S i)))) (uf (S i)) (jT (S i))*WG ka i ->
 1<=mg<=20 -> (Pnx (dP (ds (S i)))+39<=lo)%nat ->
 (hi+lin3f27_link.rowGrow (ds (S i)) (bT (S i)) (uf (S i)) (Mf (S i))+3<=lin3e714_train.limit (dP (ds (S i))))%nat ->
 rowGuardG mg (ds (S i)) (bT (S i)) (uf (S i)) (Mf (S i)) (cutFields (ds (S i)) (bT (S i)) (Hf (S i)) (qf (S i))) (fr,3%nat) lo hi.
Proof.
 intros I G Mg Lo Hi. destruct (lin3i43_rows.coordSS ka i) as (El & Ek & Ep).
 pose proof (rect_lowW 13 25 25 0 Uf Kf i (rects_tower17 i ltac:(clear - I;lia))) as R.
 pose proof (base_mass _ _ _ _ _ R) as M. rewrite El,Ek in M.
 exact (cut_gen (S i) _ _ _ (WG ka i) mg fr lo hi ltac:(clear - I;lia) El Ek Ep R (le_n _) (le_n _) M G Mg Lo Hi).
Qed.
Theorem cut_rows j mg fr lo hi : (j<=4)%nat -> 1<=mg<=20 -> (Pnx (dP (ds j))+39<=lo)%nat ->
 (hi+lin3f27_link.rowGrow (ds j) (bT j) (uf j) (Mf j)+3<=lin3e714_train.limit (dP (ds j)))%nat ->
 rowGuardG mg (ds j) (bT j) (uf j) (Mf j) (cutFields (ds j) (bT j) (Hf j) (qf j)) (fr,3%nat) lo hi.
Proof.
 intros J Mg Lo Hi. destruct j as [|j].
 - destruct (lin3i43_rows.coordS0 ka) as (El & Ek & Ep).
   pose proof (lin3i40_inst.rect_low3 13 25 25 0 _ _ _ rect_three17) as R.
   pose proof (base_mass _ _ _ _ _ R) as M. rewrite El,Ek,unit_three in M.
   
 Local Opaque Nat.add Nat.mul.
 exact (cut_gen 0 _ _ _ (TBL ka) mg fr lo hi J El Ek Ep R (le_n _) (le_n _) M first_three Mg Lo Hi).
 - apply cut_tower;[clear - J;lia| |exact Mg|exact Lo|exact Hi].
   destruct j as [|j];[exact first_four|]. destruct j as [|j];[exact first_five|]. destruct j as [|j];[exact first_six|].
   destruct j as [|j];[exact first_seven|]. exfalso. clear - J. lia.
Qed.
Local Transparent Nat.add Nat.mul.
Theorem rect_last : exists W, rowRect (ds 11) W (xs 11%nat) 48 25.
Proof.
 destruct (rects_tower17 9 (le_n _)) as [R C].
 pose (Ug:=fun i:nat=>match i with 10%nat => 48%nat | _ => Uf i end). pose (Kg:=fun i:nat=>match i with 10%nat => 25%nat | _ => Kf i end).
 pose (sg:=fun _:nat=>1%nat).
 assert (I9:priceInv ka 2 lin3e40_x.ucf3A (ka+11) 0 0 0 (fun _=>0%nat) (fun _=>0%nat) (fun _=>0%nat)
   (W5 ka) (childClock (e4 ka 0) (childClock (d3K (level 13) 17 17 0) (am ka 0) 0%nat)) Ug Kg (fun _=>1) 9) by exact (conj R C).
 assert (St:lin3w08_tower.spareStep Ug Kg sg 9).
 { unfold lin3w08_tower.spareStep,Ug,Kg,sg. cbv beta iota.
   split;[clear;unfold Uf,Kf,Hf,qf;lia|]. split;[clear;lia|]. split;[clear;unfold Uf,Hf,qf;lia|]. split;[clear;unfold Uf,Hf,qf;lia|].
   split;[apply le_n|]. split;[clear;unfold Kf,Hf;lia|]. split;[exact (spare_ok 1 10 ltac:(clear;lia))|].
   assert (E:(Uf 9-(12+4*48))%nat=2%nat) by (clear;unfold Uf,Hf,qf;lia). rewrite E.
   refine (slack_alg 595 _ 1 25 _ (le_n _) _ _);[clear;lia|clear;lia|].
   pose proof (lam_big 10) as L. refine (Z.le_trans _ _ _ L _). change (Z.of_nat 2) with 2. pose proof (lin3e40_w4.lamT_ge 12) as G. clear - G. nia. }
 pose proof (lin3w08_tower.spare_next ka _ Ug Kg sg 9 K17 ltac:(clear;lia) I9 St) as I10.
 eexists. exact (rect_lowW 13 25 25 0 Ug Kg 10 I10).
Qed.
Section TieRow.
Variables (i U K h:nat) (W:Z) (mg:Z) (lo hi:nat) (fr:lin3f27_link.front).
Hypothesis R : rowRect (ds (S i)) W (xs (S i)) U K.
Hypothesis Mg : 1<=mg<=40.
Hypothesis Lo : (Pnx (dP (ds (S i)))+39<=lo)%nat.
Local Notation room q := (hi+((thirdDate h+q)+3*dP (ds (S i))+10)+3<=lin3e714_train.limit (dP (ds (S i))))%nat.
Local Notation res q f := (rowGuardG mg (ds (S i)) (bT (S i)) (thirdDate h+q) (thirdDate h+q) (cutFields (ds (S i)) (bT (S i)) h q) (fr,3%nat) lo hi /\
 rowFrontG (ds (S i)) (bT (S i)) (thirdDate h+q) (thirdDate h+q) (cutFields (ds (S i)) (bT (S i)) h q) (fr,3%nat)=(f,3%nat)).
Theorem fee_row : (9+4*h<=U)%nat -> (4+2*h<=K)%nat -> room 1%nat -> res 1%nat (match fr with F1 => FE | _ => FV end).
Proof.
 rewrite (lin3i27_grow.baseT_low 13 d2 ds (S i)). intros HU HK Hi. destruct (lin3i43_rows.coordSS ka i) as (El & Ek & Ep).
 exact (tie_fee ka (S (S (S i))) (ds (S i)) W (xs (S i)) U K h mg lo hi K7 El Ek Ep R Mg Lo fr HU HK Hi).
Qed.
Theorem word_row : fr<>F1 -> (10+4*h<=U)%nat -> (5+2*h<=K)%nat -> room 2%nat -> res 2%nat F1.
Proof.
 rewrite (lin3i27_grow.baseT_low 13 d2 ds (S i)). intros N HU HK Hi. destruct (lin3i43_rows.coordSS ka i) as (El & Ek & Ep).
 exact (tie_word ka (S (S (S i))) (ds (S i)) W (xs (S i)) U K h mg lo hi K7 El Ek Ep R Mg Lo fr N HU HK Hi).
Qed.
Theorem none_row : fr<>FV -> (8+4*h<=U)%nat -> (4+2*h<=K)%nat -> room 0%nat -> res 0%nat fr.
Proof.
 rewrite (lin3i27_grow.baseT_low 13 d2 ds (S i)). intros N HU HK Hi. destruct (lin3i43_rows.coordSS ka i) as (El & Ek & Ep).
 exact (tie_none ka (S (S (S i))) (ds (S i)) W (xs (S i)) U K h mg lo hi K7 El Ek Ep R Mg Lo fr N HU HK Hi).
Qed.
End TieRow.
Theorem tie_fees i mg lo hi fr : (4<=i<=8)%nat -> 1<=mg<=40 -> (Pnx (dP (ds (S i)))+39<=lo)%nat ->
 (hi+((thirdDate (Hf (S i))+1)+3*dP (ds (S i))+10)+3<=lin3e714_train.limit (dP (ds (S i))))%nat ->
 rowGuardG mg (ds (S i)) (bT (S i)) (thirdDate (Hf (S i))+1) (thirdDate (Hf (S i))+1) (cutFields (ds (S i)) (bT (S i)) (Hf (S i)) 1) (fr,3%nat) lo hi /\
 rowFrontG (ds (S i)) (bT (S i)) (thirdDate (Hf (S i))+1) (thirdDate (Hf (S i))+1) (cutFields (ds (S i)) (bT (S i)) (Hf (S i)) 1) (fr,3%nat)
  =(match fr with F1 => FE | _ => FV end,3%nat).
Proof.
 intros I Mg Lo Hi. destruct (rects17 (S i) ltac:(clear - I;lia)) as (W & U & K & R & HU & HK).
 assert (Q:qf (S i)=1%nat).
 { do 4 (destruct i as [|i];[exfalso;clear - I;lia|]). do 5 (destruct i as [|i];[reflexivity|]). exfalso. clear - I. lia. }
 rewrite Q in HU. apply (fee_row i U K _ W mg lo hi fr R Mg Lo);[|clear - HK;lia|exact Hi]. clear - HU. lia.
Qed.
Theorem tie_ten mg lo hi fr : fr<>F1 -> 1<=mg<=40 -> (Pnx (dP (ds 10))+39<=lo)%nat ->
 (hi+((thirdDate (Hf 10)+2)+3*dP (ds 10)+10)+3<=lin3e714_train.limit (dP (ds 10)))%nat ->
 rowGuardG mg (ds 10) (bT 10%nat) (thirdDate (Hf 10)+2) (thirdDate (Hf 10)+2) (cutFields (ds 10) (bT 10%nat) (Hf 10) 2) (fr,3%nat) lo hi /\
 rowFrontG (ds 10) (bT 10%nat) (thirdDate (Hf 10)+2) (thirdDate (Hf 10)+2) (cutFields (ds 10) (bT 10%nat) (Hf 10) 2) (fr,3%nat)=(F1,3%nat).
Proof.
 intros N Mg Lo Hi. destruct (rects17 10 (le_n _)) as (W & U & K & R & HU & HK). change (qf 10) with 2%nat in HU.
 apply (word_row 9 U K _ W mg lo hi fr R Mg Lo N);[|exact HK|exact Hi]. clear - HU. lia.
Qed.
Theorem tie_last mg lo hi fr : fr<>FV -> 1<=mg<=40 -> (Pnx (dP (ds 11))+39<=lo)%nat ->
 (hi+((thirdDate 10+0)+3*dP (ds 11)+10)+3<=lin3e714_train.limit (dP (ds 11)))%nat ->
 rowGuardG mg (ds 11) (bT 11%nat) (thirdDate 10+0) (thirdDate 10+0) (cutFields (ds 11) (bT 11%nat) 10 0) (fr,3%nat) lo hi /\
 rowFrontG (ds 11) (bT 11%nat) (thirdDate 10+0) (thirdDate 10+0) (cutFields (ds 11) (bT 11%nat) 10 0) (fr,3%nat)=(fr,3%nat).
Proof.
 intros N Mg Lo Hi. destruct rect_last as (W & R).
 exact (none_row 10 48 25 10 W mg lo hi fr R Mg Lo N ltac:(clear;lia) ltac:(clear;lia) Hi).
Qed.
