(* lin3xf4_slot (written by work/lin3xf4/gen_slot.py; proof body follows lin3xd7_spent.spent_okG2, for any row d r and any first date S (thirdDate j)) *)
From L3 Require lin3e525_tick lin3e729_caller lin3xf4_cut.
From L3 Require lin3e20_zone lin3e27_merge lin3e288_reserve lin3e34_tr lin3e38_lvl lin3e40_w4 lin3e41_fin lin3e41_tow lin3e42_fast lin3e565_pass lin3e565_seed lin3e565_tail lin3e566_core lin3e566_law lin3e566_stream lin3e570_block lin3e570_row lin3e570_slots lin3e572_depth lin3e572_real lin3e573_order lin3e653_start lin3e659_bound lin3e665_align lin3e669_align lin3e695_edge lin3e695_turn lin3e716_iter lin3e722_cap lin3e722_place lin3e722_price lin3e723_intro lin3e724_tok lin3e725_tag lin3e729_ready lin3e735_plain lin3e767_fund lin3e767_walk lin3e93_sweep lin3e9_unit lin3f10_guard lin3f27_link lin3f34_rows lin3f56_lean lin3f58_keep lin3f58_third lin3f62_scale lin3h97_row lin3h97_scan lin3i42_link lin3i49_final lin3i49_form lin3m2_ahalf lin3r13_psi lin3v11_tierows lin3w12_guards lin3w54_third lin3x04_gap lin3x04_spent lin3e437_six lin3e554_source lin3e550_first lin3e668_law lin3e671_law lin3e786_ready lin3e786_switch lin3e786_test lin3e772_index lin3e774_residue lin3f26_base lin3h95_scale lin3v18_second lin3v18_slot lin3w03_size lin3w11_rows lin3w48_c_w11_tests lin3w48_c_w17_two lin3w48_c_w18_two lin3w54_wlevel lin3e83_law.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e573_order lin3e659_bound lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e716_iter lin3e669_align lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e669_align lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
From L3 Require Import lin3e27_merge lin3e42_fast lin3e722_cap lin3e722_price lin3e723_intro lin3e724_tok lin3f10_guard lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_fin lin3e42_fast lin3e653_start lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e570_slots lin3e570_block lin3e725_tag lin3e722_price lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e41_tow lin3e42_fast.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3m2_ahalf lin3r13_psi lin3e9_unit lin3e20_zone lin3e27_merge lin3e34_tr.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
From L3 Require Import lin3f10_guard lin3e659_bound lin3e716_iter lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e725_tag lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
From L3 Require Import lin3f27_link lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3f27_link lin3e725_tag lin3e570_block lin3e767_fund lin3e722_price.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e566_stream lin3e288_reserve lin3e570_slots lin3e42_fast lin3e27_merge lin3e724_tok lin3e565_pass lin3e34_tr lin3f27_link lin3e767_fund.
Local Open Scope nat_scope.


Theorem spent_slot d r j : let P:=dP d in let x:=S (thirdDate j) in
 lin3e725_tag.plainRow d r -> RegA P -> (2<=dlam d)%Z -> (forall i,1<=i<x -> lin3e722_price.earlyPrice P (rowPrice d r i)) ->
 (0<=rowPrice d r x<=11*4^Z.of_nat P)%Z ->
 lin3i42_link.botOKG P (FE,3) (lin3xf4_cut.spentOf d r x).
Proof.
 intros P x Pl R L2 Pay Yb.
 pose proof (proj1 (proj2 Pl)) as D. fold P in D.
 pose proof (proj1 (proj1 R)) as L976. assert (L128:128<=P) by lia.
 assert (D4:P mod 4=0) by exact D. pose proof (proj1 Yb) as Y0.
 assert (Tj:thirdLength x=j).
 { unfold x,thirdLength,thirdDate. pose proof (Nat.div_mod (S (9+4*j)-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (S (9+4*j)-9) 4 ltac:(lia)). lia. }
 assert (Y:x=S (thirdDate j)) by reflexivity.
 assert (Ym:(rowPrice d r x mod 4=3)%Z).
 { exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)). }
 assert (H4:thirdDate j=localDate j+4) by (unfold thirdDate,localDate;lia).
 pose proof (returned_band P _ _ _ R D (Pay (S (localDate j)) ltac:(lia)) (Pay (S (S (localDate j))) ltac:(lia)) (Pay (localDate j+3) ltac:(lia))) as B.
 assert (W:priceB P (savedAt d r (thirdDate j) (rowGap d r j)) /\ residueB P (savedAt d r (thirdDate j) (rowGap d r j))=3).
 { rewrite <-(kept_gap d r j L2).
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia.
   rewrite <-Y. exact (lin3x04_spent.saved_price2 P _ _ _ R D (Pay (thirdDate j) ltac:(unfold x,thirdDate;lia)) Yb B). }
 destruct W as (Pb & Rb).
 destruct (lin3x04_gap.gap_large2 P (rowPrice d r x) 0 R D4 L128 (conj Yb Ym) ltac:(lia)) as ((G0 & G1) & Gr).
 assert (Eg:Z.to_N (Z.of_N (slotFee d r x)-4-MRof P (rowPrice d r x))=savedAt d r (thirdDate j) (rowGap d r j)).
 { unfold slotFee. cbv zeta. rewrite Tj. fold P. unfold savedAt,save. fold P. cbv zeta. rewrite <-Y. unfold MRof. apply f_equal.
   repeat match goal with |- context[Z.of_N ?a] => generalize (Z.of_N a) end.
   repeat match goal with |- context[Z.of_nat (cOv ?a)] => generalize (Z.of_nat (cOv a)) end.
   repeat match goal with |- context[psi ?a ?b] => generalize (psi a b) end.
   generalize (PEc (S P) (KR P) true),(128*4^Z.of_nat P*rowPrice d r x)%Z. clear. intros. lia. }
 assert (Ef:lin3e729_caller.returnFields d r x=(S (thirdDate j/2),lin3e525_tick.sixGap P,Some (slotFee d r x),None)).
 { pose proof (lin3e767_fund.phase_one d r x ltac:(rewrite Tj;reflexivity)) as F. rewrite Tj in F. exact F. }
 unfold lin3xf4_cut.spentOf. rewrite Ef. unfold lin3xf4_cut.spendSlot. fold P. rewrite Eg.
 cbn [lin3i42_link.botOKG].
 split;[reflexivity|]. split;[exact D4|]. split.
 - unfold lin3e722_place.priceA. split;[|exact Gr]. split.
   + rewrite p4_eq. pose proof (og_full P R) as O. cbv zeta in O.
     assert (A1:(1<=4^Z.of_nat P)%Z) by (pose proof (Z.pow_pos_nonneg 4 (Z.of_nat P) ltac:(lia) ltac:(lia));lia).
     revert A1 O Y0. generalize (OGc (S P) (KR P) true) (rowPrice d r x) (4^Z.of_nat P)%Z. clear. intros O1 b A A1 O Y0.
     assert (J0:(0<=(128*A+1)*b+O1)%Z) by nia.
     rewrite (Z2N.id _ J0). nia.
   + assert (Q:(64*p4 (2*P+4)<=p4 (Pnx P))%Z).
     { unfold Pnx. replace (4*P+8) with ((2*P+4)+(2*P+4)) by lia. assert (N3:3<=2*P+4) by lia. revert N3. generalize (2*P+4). intros n N3.
       rewrite !p4_eq,Nat2Z.inj_add,Z.pow_add_r by lia.
       assert (S6:(4^3<=4^Z.of_nat n)%Z) by (apply Z.pow_le_mono_r;lia).
       change (4^3)%Z with 64%Z in S6. revert S6. generalize (4^Z.of_nat n)%Z. clear. intros. nia. }
     revert G1 Q. generalize (p4 (Pnx P)) (p4 (2*P+4)). clear. intros. lia.
 - split;[exact Pb|]. split;[exact (proj1 (proj2 R))|exact Rb].
Qed.
