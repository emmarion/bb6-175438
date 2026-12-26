(* lin3xz1_spent (stage lin3xz1; written by work/lin3xz1/gen5.py, spent_slot from lin3ya8_z_xu0_walk): THE UNPAID ROW AT A DATE 2 mod 4, ONE BEFORE ITS LAST DATE, WHOSE VISIT IS SPENT.  The row (d,r), the date x, the index i are arguments (lin3xz1_plain.plainDate).
   spent_visit1 : the visit (premises of lin3xu8_visit.spent_visit: trainPrice, room);  spent_walk : no layer, exits F1 (from FE / KV), FV (from F1);  spent_raised : last date S (S x), marker 0 gone. *)
From L3 Require lin3xz1_walk lin3xz1_plain lin3xu8_visit lin3e774_inside.
From L3 Require lin3e111_marg lin3e137_cnt lin3e227_upper lin3e257_budget lin3e27_geo lin3e554_source lin3e671_law lin3e699_guard lin3e699_pin lin3e712_rest lin3e786_fields lin3f01_enter lin3f01_trail.
From L3 Require lin3ya2_lean lin3v11_tie lin3e729_caller lin3e729_row lin3xu0_row lin3ya8_z_xt0_tall lin3w12_rowg lin3xs6_z_w12_rowg lin3xs6_z_w03_size lin3xs6_z_xi2_link lin3xi2_gone lin3xi2_spent lin3xd7_spent lin3exv_edge lin3xf5_mark lin3x92_cap lin3x92_scan lin3e716_turn lin3i12_fee lin3x93_wide lin3e669_align lin3i12_keep lin3e768_pass.
From L3 Require lin3e40_w4 lin3e573_order lin3e665_align lin3e669_align lin3e695_edge lin3e695_turn lin3e716_iter lin3e722_place lin3e722_price lin3e725_tag lin3e767_walk lin3e93_sweep lin3xs6_z_f10_guard lin3f34_rows lin3f56_lean lin3f58_keep lin3h97_row lin3h97_scan lin3i42_link lin3i49_form lin3xs6_z_i49_form lin3xs6_z_w12_guards lin3x04_gap lin3x04_spent.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e573_order lin3e659_bound lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e669_align lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e669_align lin3e93_sweep.
From L3 Require Import lin3e27_merge lin3e42_fast lin3e722_cap lin3e722_price lin3e723_intro lin3e724_tok lin3f10_guard lin3xs6_z_f10_guard lin3e93_sweep.
From L3 Require Import lin3e41_fin lin3e42_fast lin3e653_start lin3e565_tail lin3e566_core lin3e565_seed lin3e570_row lin3e570_slots lin3e570_block lin3e725_tag lin3e722_price lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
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
From L3 Require Import lin3f10_guard lin3xs6_z_f10_guard lin3e659_bound lin3e716_iter lin3e93_sweep.
From L3 Require Import lin3e38_lvl lin3e653_start lin3e725_tag lin3e93_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e93_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e725_tag lin3e570_block lin3e767_fund lin3e722_price.
From L3 Require Import lin3e566_stream lin3e288_reserve lin3e570_slots lin3e42_fast lin3e27_merge lin3e724_tok lin3e565_pass lin3e34_tr lin3f27_link lin3xs6_z_f27_link lin3e767_fund.
From L3 Require Import lin3xu0_walk.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
From L3 Require Import lin3r_rules.
Local Notation limit := lin3e714_train.limit.
Local Notation rOK := lin3xs6_z_f10_guard.rOK.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation slotRuns := lin3e729_slots.slotRuns.
Local Notation walkB := lin3ya8_z_xv4_link.walkB.
Section Spent.
Variables (d:ldat) (r:Z) (x i:nat).
Hypothesis H : lin3xz1_plain.plainDate d r x i.
Local Notation P := (dP d).
Definition fields : lin3e257_budget.fields := lin3f34_rows.paidFields (dP d) (rowPrice d r x) (slotFee d r x).
Theorem spent_slot : x mod 4=2 -> lin3i42_link.botOKG (dP d) (FE,3) (fields).
Proof.
 intro M4. unfold fields. pose proof H as (Rg & Pl & _ & X12 & Cap & Tl & early & _). pose proof (lin3xz1_plain.facts d r x i H) as (_ & _ & lam2 & _).
 set (P:=dP d).
 assert (R:RegA P) by exact Rg.
 pose proof (proj1 (proj2 Pl)) as D. fold P in D.
 pose proof (proj1 (proj1 R)) as L976. assert (L128:128<=P) by lia.
 assert (D4:P mod 4=0) by exact D.
 set (h:=thirdLength x).
 assert (Y:x=S (thirdDate h)).
 { unfold h,thirdLength,thirdDate. pose proof (Nat.div_mod x 4 ltac:(lia)). pose proof (Nat.div_mod (x-9) 4 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)). lia. }
 assert (Y0:(0<=rowPrice d r x)%Z).
 { pose proof (proj1 Pl) as V'. pose proof (Nat.Div0.mul_div_le x 2).
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V'))))) (lin3e669_align.floor_value d r x (x/2) V' ltac:(lia))). }
 change (rowPrice d r x<lin3e227_upper.tollL P)%Z in Tl.
 pose proof (lin3x04_spent.toll_eleven P R) as Te.
 assert (Yb:(0<=rowPrice d r x<=11*4^Z.of_nat P)%Z) by lia.
 assert (Ym:(rowPrice d r x mod 4=3)%Z).
 { exact (lin3e725_tag.plain_digit d r x (x/2) Pl ltac:(pose proof (Nat.Div0.mul_div_le x 2);lia)). }
 pose proof early as Pay. change (dP d) with P in Pay.
 assert (H4:thirdDate h=localDate h+4) by (unfold thirdDate,localDate;lia).
 pose proof (returned_band P _ _ _ R D (Pay (S (localDate h)) ltac:(lia)) (Pay (S (S (localDate h))) ltac:(lia)) (Pay (localDate h+3) ltac:(lia))) as B.
 assert (W:priceB P (savedAt d r (thirdDate h) (rowGap d r h)) /\ residueB P (savedAt d r (thirdDate h) (rowGap d r h))=3).
 { rewrite <-(kept_gap d r h lam2).
   unfold savedAt,keptAt,feeAt,returnGap. fold P.
   change 2%N with (Z.to_N 2). rewrite <-Z2N.inj_sub by lia.
   rewrite <-Y. exact (lin3x04_spent.saved_price2 P _ _ _ R D (Pay (thirdDate h) ltac:(lia)) Yb B). }
 destruct W as (Pb & Rb).
 destruct (lin3x04_gap.gap_large2 P (rowPrice d r x) 0 R D4 L128 (conj Yb Ym) ltac:(lia)) as ((G0 & G1) & Gr).
 assert (Eg:Z.to_N (Z.of_N (slotFee d r x)-4-MRof P (rowPrice d r x))=savedAt d r (thirdDate h) (rowGap d r h)).
 { unfold slotFee. cbv zeta. fold h P. unfold savedAt,save. fold P. cbv zeta. rewrite <-Y. unfold MRof. apply f_equal.
   repeat match goal with |- context[Z.of_N ?a] => generalize (Z.of_N a) end.
   repeat match goal with |- context[Z.of_nat (cOv ?a)] => generalize (Z.of_nat (cOv a)) end.
   repeat match goal with |- context[psi ?a ?b] => generalize (psi a b) end.
   generalize (PEc (S P) (KR P) true),(128*4^Z.of_nat P*rowPrice d r x)%Z. clear. intros. lia. }
 unfold lin3f34_rows.paidFields,lin3e767_walk.spentSlot. fold P. rewrite Eg.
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
Hypothesis M4 : x mod 4=2.
Lemma spent_shape : exists n G g,fields=(n,G,None,Some g).
Proof. pose proof (spent_slot M4) as B. unfold fields,lin3f34_rows.paidFields,lin3e767_walk.spentSlot in *. do 3 eexists. reflexivity. Qed.
Lemma spent_E mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotE P mg F1 (slotRuns P fields).
Proof.
 intros A0 A1. destruct (lin3xz1_plain.facts d r x i H) as (Big & _). apply lin3xz1_walk.plain_E;[lia|exact A0|exact A1|exact (spent_slot M4)|].
 destruct spent_shape as (n & G & g & ->). reflexivity.
Qed.
Lemma spent_F1 mg : rOK mg -> rOK (mg+1) -> lin3xz1_walk.slotF1 P mg FV (slotRuns P fields).
Proof.
 intros A0 A1. destruct (lin3xz1_plain.facts d r x i H) as (Big & _). pose proof (spent_slot M4) as B. destruct spent_shape as (n & G & g & E). rewrite E in *.
 apply lin3xz1_walk.plain_F1;[lia|exact A0|exact A1| |reflexivity]. destruct B as (_ & B). split;[right;reflexivity|exact B].
Qed.
Theorem spent_visit1 A R z c : (dM d<rowPrice d r x)%Z -> lin3e774_inside.trainPrice d (rowPrice d r x) -> (lin3e34_tr.MRof P (rowPrice d r x)<=Z.of_N (slotFee d r x)-4)%Z ->
 lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (lin3e570_row.rowIn d r) (S x) A -> A R x z c -> lin3e729_caller.returnedRow d r x z [] ->
 exists dst,c -[tm]->* dst /\ A (lin3e766_roll.afterPasses d r (S x) (x/2) (S x) (slotRuns P fields R)) (S x) [] dst.
Proof.
 intros Q Tp Rm Fl Wk Sa Rt. pose proof H as (_ & _ & Rdy & X12 & _ & Tl & _).
 assert (Ev:x mod 2=0) by (pose proof (Nat.div_mod_eq x 4);replace x with (2*(2*(x/4)+1)) by lia;rewrite Nat.mul_comm;apply Nat.Div0.mod_mul).
 assert (Ph:x=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength x))).
 { unfold thirdLength,thirdDate. pose proof (Nat.div_mod x 4 ltac:(lia)). pose proof (Nat.div_mod (x-9) 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (x-9) 4 ltac:(lia)). lia. }
 destruct (lin3xu8_visit.spent_visit A d r i x (S x) R z c Fl Wk ltac:(lia) Ph Rdy (conj Q Tl) Tp Rm Sa Rt) as (dst & Run & Out). exists dst. split;[exact Run|].
 unfold lin3f27_link.rowRuns in Out. rewrite (lin3xd7_spent.half_evenS x Ev) in Out. exact Out.
Qed.
Theorem spent_walk mg fr lo hi : rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+lin3f27_link.rowGrow d r x (S x)+4<=limit P ->
 walkB mg P (fr,3) (lin3xz1_walk.edgeF F1 FV fr,3) lo hi (lin3f27_link.rowGrow d r x (S x)) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) (S x) (slotRuns P fields T)).
Proof. exact (lin3xz1_plain.edge_walk d r x i H _ _ _ spent_E spent_F1 mg fr lo hi). Qed.
Theorem spent_raised mg fr lo hi : lin3exv_edge.spentMark d r (S x) -> lin3e716_turn.digitOK d r (S x) -> fr<>FV -> rOK mg -> rOK (mg+1) -> Z.to_nat (mg-536870912)+(Pnx P+39)<=lo -> hi+lin3f27_link.rowGrow d r x (S (S x))+4<=limit P ->
 walkB mg P (fr,3) (F1,3) lo hi (lin3f27_link.rowGrow d r x (S (S x))) 1 (fun T=>lin3e766_roll.afterPasses d r (S x) (x/2) (S (S x)) (slotRuns P fields T)).
Proof. exact (lin3xz1_plain.edge_raised d r x i H _ _ spent_E mg fr lo hi). Qed.
End Spent.
