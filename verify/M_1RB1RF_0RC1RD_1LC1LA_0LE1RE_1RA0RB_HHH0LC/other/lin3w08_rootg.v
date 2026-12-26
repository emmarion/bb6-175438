From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_gate lin3e257_measured lin3e259_index lin3e27_geo lin3e305_room lin3e309_factors lin3e35_kap lin3e38_fin lin3e38_k2 lin3e38_lvl lin3e38_sz lin3e39_inst lin3e41_tow lin3e512_turn lin3e547_product lin3e547_unit lin3e555_order lin3e573_order lin3e659_bound lin3e663_drift lin3e663_rate lin3e664_head lin3e669_align lin3e675_zero lin3e695_base lin3e707_token lin3e714_train lin3e716_iter lin3e722_price lin3e725_tag lin3e735_plain lin3e772_index lin3e9_unit lin3f10_guard lin3f27_link lin3h15_e504_hist lin3h15_e505_pay lin3h15_e505_step lin3h17_e512_turn lin3h17_e546_gate lin3h68_root lin3h70_root lin3h78_wide lin3h92_meter lin3h95_root lin3h95_scale lin3h97_row lin3h98_mass lin3h99_nine lin3h99_price lin3i42_link lin3i43_mass lin3i43_root lin3i43_rslot lin3v13_link lin3v13_scan lin3w08_occ lin3w08_pow lin3w08_root lin3w08_turn lin3w09_rect lin3x03_mid lin3x05_wide lin3x07_lend lin3x08_plug lin3x08_ready lin3x08_seventeen.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e38_fin.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3f10_guard lin3e221_loop lin3e223_place lin3e512_turn lin3h15_e504_hist lin3e41_tow lin3e20_zone.
Import ListNotations.
From L3 Require Import lin3h15_e505_step lin3h15_e505_pay lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque lin3e227_relay.balanceAt.
Local Open Scope nat_scope.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation APz := lin3e9_unit.AP.
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation RLt := (@lin3h17_e546_gate.rootLimit true).
Local Open Scope nat_scope.
Local Transparent lin3e675_zero.fitsRow.
Section Line.
Variables (n m:nat).
Local Notation ka := (level n).
Local Notation d0 := (lin3e257_measured.lowD ka 3).
Local Notation r0 := (@lin3h15_e504_hist.due true ka 0).
Local Notation QL := (lastTurnL ka).
Local Notation C := (4*m+13).
Local Notation P0 := (upperP ka).
Local Notation x0 := (valueAt d0 r0 C (markerAt 2 C)).
Hypothesis K : 7<=ka<=17.
Hypothesis Ready : lin3x08_ready.rootReady n (S C).
Hypothesis Lim : forall Q, Q<C -> RLt ka Q.
Hypothesis Low : (15*lin3e772_index.chargeAt P0 x0<=112*4^Z.of_nat P0)%Z.
Hypothesis Zero : (valueAt d0 r0 QL 0<=APz (dP d0))%Z.
Hypothesis Big : 2*(8*ka+64)<=C.
Lemma k7 : 7<=ka. Proof. clear - K. lia. Qed.
Lemma pl0 : lin3e725_tag.plainRow d0 r0. Proof.
 split;[exact (proj1 (lin3h70_root.bottom_readyL true ka k7))|]. split.
 - rewrite (lin3h95_root.root_size ka 3). apply Nat.mod_divide;[clear;lia|]. exists (PK ka+2). unfold Pnx. clear. lia.
 - intro x. rewrite (lin3h95_root.root_lam ka 3),(lin3h95_root.root_kap ka 3). exact (lin3e735_plain.tier_residue ka 0 k7 x).
Qed.
Lemma low_four : (x0<=4*4^Z.of_nat P0)%Z.
Proof. pose proof Low as L. unfold lin3e772_index.chargeAt in L. pose proof (Z.pow_nonneg 4 (Z.of_nat P0) ltac:(clear;lia)) as N. revert L N. generalize x0 (4^Z.of_nat P0)%Z. clear. intros. lia. Qed.
Lemma low_ap : (x0<=APz (dP d0))%Z.
Proof.
 pose proof Low as L. unfold lin3e772_index.chargeAt in L.
 rewrite (lin3h95_root.root_size ka 3) in *. pose proof (proj1 (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia))) as S9.
 pose proof (lin3h78_wide.ap_form P0 (lin3e38_lvl.regPL ka 1 ltac:(clear - K;lia))) as A. change (lin3e38_lvl.PL ka 1) with P0 in S9.
 change (Pnx (PK ka)) with P0. rewrite A. pose proof (lin3w09_rect.four_big P0 ltac:(clear - S9;lia)) as F.
 revert L F S9. generalize x0 (4^Z.of_nat P0)%Z P0. clear. intros. lia.
Qed.
Lemma mark_c : markerAt 2 C=2*m+7.
Proof. unfold lin3e259_index.markerAt. replace (C+1) with ((2*m+7)*2) by (clear;lia). rewrite Nat.div_mul by (clear;lia). clear. lia. Qed.
Lemma mark_s : markerAt 2 (S C)=2*m+7.
Proof. unfold lin3e259_index.markerAt. rewrite <-(Nat.div_unique (S C+1) 2 (2*m+7) 1) by (clear;lia). clear. lia. Qed.
Theorem line_layers : S C<QL /\ lin3v13_scan.guardsV d0 r0 (S C) (markerAt 2 (S C)) (S (QL-S C)).
Proof.
 destruct Ready as (_ & Keep & Late). split;[exact Late|].
 destruct (lin3h70_root.bottom_readyL true ka k7) as [V A].
 assert (Pq:0<wideMarker d0 r0 QL) by (apply lin3i43_root.pos_wide;[clear - Late;lia|exact Zero]).
 assert (Pos:forall a,a<=QL-S C -> 0<wideMarker d0 r0 (S C+a)).
 { intros a Le. destruct (Keep a) as (_ & _ & Fo & _).
   pose proof (proj2 (lin3e663_drift.drift d0 r0 (S C+a) 0 (QL-(S C+a)) (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as I0.
   replace (S C+a+(QL-(S C+a))) with QL in I0 by (clear - Le Late;lia). clear - I0 Pq. lia. }
 intros a J. cbv zeta.
 split;[exact (Pos a ltac:(clear - J;lia))|]. split;[exact (Keep a)|]. split.
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + rewrite Nat.add_0_r,mark_s. apply lin3e725_tag.tags_before;[exact pl0|clear;lia|].
     intros j Hj. pose proof V as (D & _ & Cap & _). pose proof low_ap as XA. rewrite mark_c in XA.
     refine (Z.le_trans _ _ _ (lin3e573_order.mark_order d0 r0 C j C (2*m+7) D Cap ltac:(clear - Hj;lia) ltac:(clear;lia) (le_n _) ltac:(clear - Hj;lia)) XA).
   + rewrite Nat.add_succ_r. exact (lin3e725_tag.emitted_tags d0 r0 (S C+a) pl0).
 - destruct a as [|a];cbn [lin3e716_iter.savedCount].
   + right. split;[reflexivity|]. rewrite Nat.add_0_r.
     destruct (Keep 0) as (_ & Fit & _). cbn [lin3e716_iter.savedCount] in Fit. rewrite Nat.add_0_r in Fit.
     unfold lin3e675_zero.fitsRow,lin3e664_head.pays in Fit. cbv zeta in Fit.
     destruct Fit as [X|[X Y]];[left;exact X|].
     destruct (Nat.lt_ge_cases (wideMarker d0 r0 (S C)) (markerAt 2 (S C))) as [Lt|Ge];[left;exact Lt|right].
     split;[apply Nat.le_antisymm;assumption|exact Y].
   + left. left. destruct (Keep a) as (_ & _ & Fo & _).
     pose proof (proj2 (lin3e663_drift.next_bar d0 r0 (S C+a) 0 (proj1 V) (proj1 (proj2 (proj2 V))) eq_refl Fo)) as Dn.
     change (lin3e663_rate.retreat 0) with 17 in Dn. pose proof (Pos (S a) ltac:(clear - J;lia)) as Z.
     rewrite (Nat.add_succ_r (S C) a) in Z |- *. clear - Dn Z. lia.
Qed.
Lemma early_at (v j:nat) : 2<=v -> v<C -> j=markerAt 2 v ->
 lin3e722_price.earlyPrice P0 (lin3e257_gate.outR d0 (@due true ka v) j).
Proof. intros L U ->. exact (lin3h99_price.early_gen ka v k7 L (Lim v U)). Qed.
Lemma wide_contact : lin3x05_wide.widePrice P0 (lin3e257_gate.outR d0 (@due true ka C) (2*m+7)).
Proof.
 assert (E:lin3e257_gate.outR d0 (@due true ka C) (2*m+7)=x0).
 { rewrite mark_c,(lin3h70_root.bottom_priceL true ka C (2*m+7) ltac:(clear - K;lia)). symmetry. exact (@lin3h15_e505_pay.mark_out true ka C (2*m+7) ltac:(clear - K;lia)). }
 rewrite E. destruct (lin3h70_root.bottom_readyL true ka k7) as (Vi & _).
 split;[|split;[exact low_four|]].
 - rewrite mark_c. pose proof (lin3e669_align.floor_value _ _ C (2*m+7) Vi ltac:(clear;lia)) as H.
   change (lin3e38_fin.lo2K ka<=valueAt d0 r0 C (2*m+7))%Z in H. unfold lin3e38_fin.lo2K in H. revert H. generalize (valueAt d0 r0 C (2*m+7)). clear. intros. lia.
 - apply lin3e725_tag.plain_digit;[exact pl0|rewrite mark_c;clear;lia].
Qed.
Lemma root_form : lin3x03_mid.cutRow n m 2=@advance true ka C (@advance true ka (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund true ka (2*m+4)))).
Proof. replace C with (S (2*((2*m+4)+2))) by (clear;lia). reflexivity. Qed.
Theorem line_slot : lin3i42_link.botOKG (dP d0) (FE,3) (lin3x03_mid.cutRow n m 2) /\ lin3x07_lend.frontV (lin3x03_mid.cutRow n m 2)=(F1,3).
Proof.
 rewrite root_form,(lin3h99_nine.two_adv ka (2*((2*m+4)+2)) C ((2*m+4)+2)). replace (S (2*m+4+2)) with (2*m+7) by (clear;lia).
 split;[|reflexivity].
 pose proof (lin3i43_rslot.reg_rootG ka k7) as Rg. pose proof (lin3i43_rslot.four_rootG ka) as F4.
 destruct (lin3h99_price.tops (2*m+4)) as (T1 & T2 & T3 & T4 & _).
 pose proof (lin3h99_price.refund_gen ka (2*m+4) Rg F4
   (early_at (2*(2*m+4)+1) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T1)
   (early_at (2*(2*m+4)+2) (S (2*m+4)) ltac:(clear;lia) ltac:(clear;lia) T2)
   (early_at (2*(2*m+4)+3) (S (S (2*m+4))) ltac:(clear;lia) ltac:(clear;lia) T3)) as Zr.
 pose proof (early_at (2*(2*m+4+2)) (2*m+4+2) ltac:(clear;lia) ltac:(clear;lia) T4) as A0.
 pose proof (lin3x05_wide.wide_saved P0 _ _ _ Rg F4 A0 wide_contact Zr) as S0. cbv zeta in S0. rewrite N2Z.id in S0.
 split;[reflexivity|]. split;[exact F4|]. split;[exact (lin3x05_wide.wide_middle P0 _ Rg F4 wide_contact)|].
 split;[exact (proj1 S0)|]. split;[exact (proj1 (proj2 Rg))|exact (proj2 S0)].
Qed.
Theorem line_guard (fr:lin3f27_link.front) lo hi : fr<>FV ->
 Pnx (dP d0)+39<=lo -> hi+lin3f27_link.rowGrow d0 r0 (S C) (S QL)+3<=lin3e714_train.limit (dP d0) ->
 lin3v13_link.rowGuardV 9 d0 r0 (S C) (markerAt 2 (S C)) (S QL) (lin3x03_mid.cutRow n m 2) (fr,3) lo hi /\
 0<savedCount d0 r0 (S C) (markerAt 2 (S C)) (S QL-S C).
Proof.
 intros Nf Lo Hi. destruct line_layers as (Cq & Sw).
 assert (Et:S QL-S C=S (QL-S C)) by (clear - Cq;lia).
 assert (Sv:savedCount d0 r0 (S C) (markerAt 2 (S C)) (S (QL-S C))=wideMarker d0 r0 QL).
 { rewrite lin3i43_root.saved_last. f_equal. clear - Cq. lia. }
 assert (Pq:0<wideMarker d0 r0 QL) by (apply lin3i43_root.pos_wide;[clear - Cq;lia|exact Zero]).
 assert (Ok:lin3h97_row.rowOK d0 r0 (S C)).
 { destruct (lin3h95_scale.root_lean d0 r0 ka (S C) k7 (lin3h95_root.root_sizeL ka 3) (lin3h95_root.root_lam ka 3)
     (lin3h95_root.root_kap ka 3) pl0 (proj2 (lin3h70_root.bottom_readyL true ka k7)) ltac:(clear - Big;lia)) as (_ & HA & HB & HC).
   split;[|exact (conj (lin3e695_base.root_lined ka k7) (conj HA (conj HB HC)))].
   rewrite (lin3h95_root.root_size ka 3). unfold Pnx.
   pose proof (proj1 (lin3e707_token.large_scale ka ltac:(clear - K;lia))) as B. unfold PK. clear - B. lia. }
 split;[|rewrite Et,Sv;exact Pq].
 unfold lin3v13_link.rowGuardV. cbv zeta. rewrite Et,Sv.
 split;[unfold lin3f10_guard.rOK;clear;lia|]. split;[unfold lin3f10_guard.rOK;clear;lia|].
 split;[exact (proj1 Ok)|]. split;[intros _;exact Ok|]. split;[exact Sw|].
 split;[exact (lin3e725_tag.emitted_tags d0 r0 QL pl0)|].
 split;[destruct (wideMarker d0 r0 QL);[exact I|destruct fr;[exact I|exact I|congruence]]|].
 assert (Ag:lin3i42_link.gapsG (fr,3) (wideMarker d0 r0 QL)=(fr,3)).
 { destruct (wideMarker d0 r0 QL);[reflexivity|]. destruct fr;[reflexivity|reflexivity|congruence]. }
 split;[intros _;rewrite Ag;split;[reflexivity|exact Nf]|].
 split;[exact (proj1 line_slot)|]. split;[exact Lo|exact Hi].
Qed.
End Line.
Local Open Scope Z_scope.
Lemma seed_nn : 0<=lin3h98_mass.seedHi 17.
Proof. vm_compute. discriminate. Qed.
Lemma lam2_T : lam2=lin3e39_inst.lamT 0. Proof. reflexivity. Qed.
Lemma zero_number : lam2^3659536409*lin3h98_mass.seedHi 17<=((lam2-1)*6*1048576)*16336*2^131712330407.
Proof.
 assert (P:0<=(lam2-1)*6*1048576*16336) by (vm_compute;discriminate).
 rewrite lam2_T.
 apply (lin3w08_pow.le_bounds _ _ (lin3w08_pow.mulU (lin3w08_pow.powU (lin3w08_pow.lamU 0) 3659536409) (lin3w08_pow.upN (lin3h98_mass.seedHi 17,0)))
   (lin3w08_pow.mulD (lin3w08_pow.dnN ((lam2-1)*6*1048576*16336,0)) (1,131712330407))).
 - assert (L:0<=lin3e39_inst.lamT 0) by (vm_compute;discriminate).
   exact (lin3w08_pow.mulU_ok _ _ _ _ (Z.pow_nonneg _ _ L) seed_nn (lin3w08_pow.powU_ok _ _ _ L (lin3w08_pow.lamU_ok 0)) (lin3w08_pow.UB_const _ seed_nn)).
 - exact (lin3w08_pow.mulD_ok _ _ _ _ (lin3w08_pow.LB_const _ P) (lin3w08_pow.LB_two 131712330407 ltac:(discriminate))).
 - vm_compute. reflexivity.
Qed.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e9_unit lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e38_fin lin3e39_inst lin3e41_tow lin3e223_place lin3e257_measured lin3e259_index lin3e305_room lin3e309_factors lin3e547_product lin3e547_unit lin3e555_order lin3e573_order lin3e669_align lin3h15_e504_hist lin3h17_e546_gate lin3h68_root.
Local Open Scope Z_scope.
Local Opaque Z.pow lin3e83_law.Yq.
Lemma close_line k v : (6<=k)%nat -> v<=((lam2-1)*6*1048576)*(lin3h98_mass.unit0 k*base_power k) -> v<=vL lam2 (kap2K k) (APz (upperP k)).
Proof.
 intros K6 H.
 pose proof (lin3e38_lvl.regPL k 1 ltac:(clear - K6;lia)) as Reg. change (lin3e38_sz.RegSz (upperP k)) in Reg.
 pose proof (lin3h98_mass.ap_low _ Reg) as Lo. fold (root_power k) in Lo.
 pose proof (kap_all k 0 ltac:(clear - K6;lia)) as Kp. change (0<=kap2K k) in Kp.
 destruct (initial_ratio k K6) as (PX & _). cbv zeta in PX.
 pose proof (lin3h98_mass.root_unit k) as EX. unfold vL.
 revert H Lo Kp PX EX. generalize (APz (upperP k)) (kap2K k) (root_power k) (lin3h98_mass.unit0 k*base_power k).
 intros vA kap X t H Lo Kp PX EX.
 assert (X6:6*X<=vA) by (clear - Lo PX EX;lia).
 assert (R2:(lam2-1)*(6*X)<=(lam2-1)*vA) by (apply Z.mul_le_mono_nonneg_l;[clear;unfold lam2;lia|exact X6]).
 rewrite EX in R2. clear - H R2 Kp. lia.
Qed.
Lemma base17 : base_power 17=2^131712330407.
Proof. unfold base_power. rewrite lin3w08_turn.scale17. reflexivity. Qed.
Theorem zero17 (u:nat) : Z.of_nat u=3659536409 -> valueAt (lowD 17 3) (@lin3h15_e504_hist.due true 17 0%nat) u 0<=APz (upperP 17).
Proof.
 intro Ub.
 assert (K:(7<=17)%nat) by (repeat constructor). assert (K6:(6<=17)%nat) by (repeat constructor).
 apply (lin3h98_mass.vl_le (kap2K 17)). rewrite (lin3h98_mass.root_mass true 17 u 0 K (Nat.le_0_l _)).
 assert (G:gainAt lam2 u 0=lam2^3659536409).
 { unfold gainAt. rewrite Nat.sub_0_r,Ub. change (Z.of_nat 0) with 0. rewrite Z.pow_0_r. apply Z.mul_1_l. }
 rewrite G. clear G. apply (close_line 17 _ K6).
 pose proof (mass_scale true 17 K6) as ES. unfold seedFactor in ES.
 assert (B9:2^9<=base_power 17) by (rewrite base17;apply Z.pow_le_mono_r;[reflexivity|discriminate]).
 pose proof (proj2 (lin3h98_mass.start_bracket 17 K6 B9)) as S1.
 pose proof zero_number as Bk. rewrite <-base17 in Bk.
 pose proof (lin3h98_mass.unit0_nonneg 17) as PU.
 assert (PG:0<=lam2^3659536409) by (apply Z.pow_nonneg;exact lin3i43_mass.lam_pos).
 revert ES S1 Bk PU PG.
 generalize (lin3h98_mass.unit0 17) (base_power 17) (startMass 17) (startMassL true 17) (lin3h98_mass.seedHi 17) (lam2^3659536409).
 intros U w s sL khi G1 ES S1 Bk PU PG.
 exact (lin3h98_mass.below_arith G1 sL s U w khi ((lam2-1)*6*1048576) PG PU ES S1 Bk).
Qed.
Local Open Scope nat_scope.
Theorem root_guard17 (fr:lin3f27_link.front) lo hi :
 let d0:=lowD (level 13) 3 in let r0:=@lin3h15_e504_hist.due true (level 13) 0 in let CR:=lin3x03_mid.cutDate lin3w08_root.m17 2 in
 let QL:=lastTurnL (level 13) in fr<>FV ->
 Pnx (dP d0)+39<=lo -> hi+lin3f27_link.rowGrow d0 r0 CR (S QL)+3<=lin3e714_train.limit (dP d0) ->
 CR<QL /\ lin3v13_link.rowGuardV 9 d0 r0 CR (markerAt 2 CR) (S QL) (lin3x03_mid.cutRow 13 lin3w08_root.m17 2) (fr,3) lo hi /\
 0<savedCount d0 r0 CR (markerAt 2 CR) (S QL-CR).
Proof.
 cbv zeta. rewrite (lin3x08_plug.date_two lin3w08_root.m17). intros Nf Lo Hi.
 pose proof lin3x08_seventeen.ready17 as Rd. rewrite (lin3x08_plug.date_two lin3w08_root.m17) in Rd.
 split;[exact (proj2 (proj2 Rd))|].
 assert (Lw:(15*lin3e772_index.chargeAt (upperP (level 13)) (valueAt (lowD (level 13) 3) (@lin3h15_e504_hist.due true (level 13) 0) (4*lin3w08_root.m17+13) (markerAt 2 (4*lin3w08_root.m17+13)))<=112*4^Z.of_nat (upperP (level 13)))%Z)
  by exact (proj1 (proj2 (proj2 lin3w08_occ.class17))).
 assert (Zr:(valueAt (lowD (level 13) 3) (@lin3h15_e504_hist.due true (level 13) 0) (lastTurnL (level 13)) 0<=APz (dP (lowD (level 13) 3)))%Z).
 { change (level 13) with 17. rewrite lin3w08_turn.last17. exact (zero17 lin3w08_turn.q17 lin3w08_turn.q17_val). }
 refine (line_guard 13 lin3w08_root.m17 _ Rd (proj1 lin3x08_seventeen.occupied17) Lw Zr _ fr lo hi Nf Lo Hi).
 - clear. unfold level. lia.
 - pose proof lin3w08_root.m17_val as V. revert V. generalize lin3w08_root.m17. clear. unfold level. intros. lia.
Qed.
