From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e226_space lin3e233_train lin3e242_fall lin3e242_limit lin3e306_contact lin3e306_descend lin3e306_gap lin3e35_kap lin3e371_end lin3e41_tow lin3e508_dist lin3e520_gaps lin3e521_scale lin3e532_budget lin3e536_flow lin3e537_cross lin3e560_gap lin3e565_seed lin3e570_row lin3e572_start lin3e583_four lin3e93_sweep lin3ex6u_c_i27_grow lin3ex6u_c_x06_w_i27_life lin3h12_route lin3h17_e512_turn lin3h18_cycle lin3h22_values lin3h30_ladder lin3h52_chain lin3h53_stack lin3i25_band lin3i25_sizes lin3i27_grow lin3r_rules lin3x03_pay lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e221_loop lin3e532_budget lin3e93_sweep lin3h12_route lin3e560_gap lin3e233_train lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e536_flow lin3e521_scale lin3e306_gap lin3e242_limit lin3e242_fall lin3e306_contact lin3e520_gaps lin3e226_space lin3h30_ladder lin3e537_cross lin3e508_dist lin3e20_zone lin3e223_place lin3h17_e512_turn lin3h22_values.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation mass := (@massAt true).
Local Notation lad := (@ladder true).
Local Notation am ka u := (@lin3h22_values.amountAt true ka u).
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
From L3 Require Import lin3e583_four lin3e570_row lin3e565_seed.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Notation routeAtD := lin3h12_route.routeAtD.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
From L3 Require Import lin3h53_stack lin3i25_sizes lin3i25_band.
Local Notation z3 := lin3e233_train.z3.
Local Notation singleton := lin3e572_start.singleton.
Local Notation fresh := lin3e520_gaps.fresh.
Local Notation spacing := lin3e521_scale.spacing.
Local Notation dbHeight := lin3e521_scale.dbHeight.
Local Notation strongPrice := lin3e560_gap.strongPrice.
Local Notation narrowSeed := lin3e536_flow.narrowSeed.
Local Notation loneAdmission := lin3e537_cross.loneAdmission.
Local Notation initialBill := lin3e583_four.initialBill.
Local Notation present := lin3e570_row.present.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation amK ka := (@lin3h22_values.amountAt true ka 0).
Local Notation readyK ka D := (@lin3h18_cycle.rowReady true ka D (@lin3h17_e512_turn.refund true ka (D-2))).
Local Notation rowK ka D z := (@lin3h52_chain.rowD true ka D z).
Local Notation exitSize := lin3e226_space.exitSize.
Local Notation creditAt := lin3e532_budget.creditAt.
Local Notation creditOf C x v p :=
 (Z.to_nat (lin3e242_fall.credit4 (PEof C) p (lin3e306_gap.deficit C x (lin3e306_descend.left_gap C v))
    (lin3e306_contact.contact_mass C x (lin3e306_descend.left_gap C v)))).
Local Opaque lin3h22_values.amountAt.
From L3 Require Import lin3i27_grow.
Local Notation matureLine := lin3x03_pay.anyLevel.
Section Tower.
Variables (n:nat) (d2:ldat) (W:Z) (U K:nat) (dsc:nat->ldat).
Local Notation ka := (level n).
Local Notation C := (Pnx (upperP (level n))).
Local Notation e := (exitSize n).
Local Notation baseT := (lin3i27_grow.baseT n d2 dsc).
Local Notation lowD := (lin3i27_grow.lowD d2 dsc).
Local Notation lowR := (lin3i27_grow.lowR n d2 dsc).
Local Notation baseT_low := (lin3i27_grow.baseT_low n d2 dsc).
Local Notation rowsUp := (lin3i27_grow.rowsUp n d2 dsc).
Local Notation rows_length := (lin3i27_grow.rows_length n d2 dsc).
Local Notation rows_cnt := (lin3i27_grow.rows_cnt n d2 dsc).
Local Notation rows_moved := (lin3i27_grow.rows_moved n d2 dsc).
Local Notation irrGrown := (lin3i27_grow.irrGrown n d2 dsc).
Local Notation irrTouched := (lin3i27_grow.irrTouched n d2 dsc).
Local Notation towerOK := (lin3ex6u_c_i27_grow.towerOK n d2 dsc).
Local Notation tower_rects := (lin3ex6u_c_i27_grow.tower_rects n d2 dsc).
Local Notation tower_linked := (lin3i27_grow.tower_linked n d2 dsc).
Local Notation linkedC_less := (lin3i27_grow.linkedC_less dsc).
Local Notation tower_bottom := (lin3i27_grow.tower_bottom n d2 dsc).
Local Notation tower_clock := (lin3i27_grow.tower_clock n d2 dsc).
Local Notation gapOK := (lin3i27_grow.gapOK n).
Local Notation pay_step := (lin3i27_grow.pay_step n dsc).
Theorem irr_grow FbN tail m y (mid:Q*tape) :
 lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (3*4^m-3) (9*4^m) -> towerOK m -> S m+5<=5*P0K ka ->
 (38*p4 (farX e C (S (S m)))<=Z.of_nat y)%Z ->
 irrGrown FbN tail m y mid ->
 exists g (dst:Q*tape), mid -[tm]->* dst /\ irrGrown FbN tail (S m) g dst /\
  (Z.of_nat y-24*p4 (farX e C (S (S m)))<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros L T HJ Pay (z & y0 & v & Far & O & St & NS & Rd).
 pose proof (proj1 (level_rows n (S m) HJ)) as Sp.
 destruct T as (T & LA & IB). pose proof (conj T (conj LA IB)) as T'.
 destruct (T m 0 ltac:(lia)) as (EP & RA & Pay0 & _).
 pose proof (farX_pos e C (S m)) as X1.
 set (p:=farX e C (S m)-1) in *. assert (Ep:S p=farX e C (S m)) by (unfold p;lia).
 rewrite <-Ep in Far. rewrite <-EP in St,NS,Sp.
 assert (EN:cnt (rowsUp 0 m) 9=9*4^m) by (rewrite rows_cnt;lia).
 pose proof (far_life e C (S m) p Ep) as EF. rewrite <-EP in EF.
 destruct L as (K7 & Room & Lim & EP2 & R & HU & HK).
 destruct (lin3ex6u_c_x06_w_i27_life.irr_life n d2 W U K FbN tail (rowsUp 0 m) (dsc m) (baseT m) (3*4^m-3) z y0 p y v mid
   ltac:(rewrite EN;exact (conj K7 (conj Room (conj Lim (conj EP2 (conj R (conj HU HK)))))))
   Rd O St (tower_linked m T' m 0 ltac:(lia)) (tower_bottom m T' EP2)
   ltac:(rewrite EN;exact (tower_clock m T')) RA Sp LA IB (Pay0 0 ltac:(lia)) NS
   ltac:(rewrite EF;exact Pay) Far) as (w & y1 & u & g & dst & Run & Far2 & O2 & St2 & NS2 & Rd2 & Lo & Hi).
 rewrite EF in Far2,Lo. rewrite EN in Far2,O2,Rd2.
 pose proof (rows_moved m 0) as RM. change (0+m) with m in RM. rewrite RM in St2.
 rewrite EP in St2,NS2. change (Pnx (rowP C (S m))) with (rowP C (S (S m))) in St2,NS2.
 pose proof (pow4_pos m) as Pm.
 assert (Eh:3*4^m-3+9*4^m=3*4^S m-3) by (rewrite (Nat.pow_succ_r' 4 m);lia).
 assert (ED:2*S (thirdDate (3*4^m-3))+2+8*(9*4^m)=2*S (thirdDate (3*4^S m-3))+2)
   by (rewrite <-Eh;unfold thirdDate;lia).
 rewrite Eh in O2. rewrite ED in Far2,Rd2.
 exists g,dst. split;[exact Run|]. split;[|exact (conj Lo Hi)].
 exists w,y1,u. exact (conj Far2 (conj O2 (conj St2 (conj NS2 Rd2)))).
Qed.
Theorem irr_grow_run FbN tail res f k : forall m y (mid:Q*tape),
 (forall j, m<=j<m+k -> lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (3*4^j-3) (9*4^j) /\ towerOK j) -> m+k+5<=5*P0K ka ->
 creditAt res e f -> farX e C (S (m+k))+3<=res -> gapOK f m y ->
 irrGrown FbN tail m y mid ->
 exists g (dst:Q*tape), mid -[tm]->* dst /\ irrGrown FbN tail (m+k) g dst /\ gapOK f (m+k) g.
Proof.
 pose proof (lin3i25_sizes.exit_ten n) as E10.
 induction k as [|k IH];intros m y mid H HJ Cr Rs (Lo & Hi) G.
 - rewrite Nat.add_0_r. exists y,mid. split;[apply evstep_refl|]. exact (conj G (conj Lo Hi)).
 - destruct (H m ltac:(lia)) as (L & T).
   pose proof (farX_up e C (S m) ltac:(lia)) as Up.
   pose proof (farX_le e C (S (S m)) k ltac:(lia)) as Le.
   replace (S (S m)+k) with (S (m+S k)) in Le by lia.
   assert (X0:exitSize n<=farX e C (S m)).
   { rewrite (farX_step e C (S m) ltac:(lia)). pose proof (farE_low e C (S m)). lia. }
   destruct (pay_step res f _ _ y X0 Up ltac:(lia) Cr Lo) as (PS & PS2).
   pose proof (lin3e508_dist.quad_pos (farX e C (S (S m)))) as PP.
   destruct (irr_grow FbN tail m y mid L T ltac:(lia) ltac:(lia) G) as (g & c1 & Run1 & G1 & Lo1 & Hi1).
   destruct (IH (S m) g c1 ltac:(intros j Hj;apply H;lia) ltac:(lia) Cr
     ltac:(replace (S m+k) with (m+S k) by lia;exact Rs) ltac:(split;lia) G1) as (g2 & dst & Run2 & G2 & GO).
   replace (S m+k) with (m+S k) in G2,GO by lia.
   exists g2,dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|exact (conj G2 GO)].
Qed.
Theorem irr_touch_top FbN tail m y (mid:Q*tape) :
 lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (3*4^m-3) (4^m) -> towerOK m -> S m+5<=5*P0K ka ->
 (38*p4 (farE e C (S (S m)))<=Z.of_nat y)%Z ->
 irrGrown FbN tail m y mid ->
 exists g (dst:Q*tape), mid -[tm]->* dst /\ irrTouched FbN tail m g dst /\
  (Z.of_nat y-24*p4 (farE e C (S (S m)))<=Z.of_nat g)%Z /\ g<=y.
Proof.
 intros L T HJ Pay (z & y0 & v & Far & O & St & NS & Rd).
 pose proof (proj1 (level_rows n (S m) HJ)) as Sp.
 destruct T as (T & LA & IB). pose proof (conj T (conj LA IB)) as T'.
 destruct (T m 0 ltac:(lia)) as (EP & RA & Pay0 & _).
 pose proof (farX_pos e C (S m)) as X1.
 set (p:=farX e C (S m)-1) in *. assert (Ep:S p=farX e C (S m)) by (unfold p;lia).
 rewrite <-Ep in Far. rewrite <-EP in St,NS,Sp.
 assert (EN:cnt (rowsUp 0 m) 1=4^m) by (rewrite rows_cnt;lia).
 pose proof (far_touch e C (S m) p Ep) as EF. rewrite <-EP in EF.
 pose proof (pow4_pos m) as Pm.
 destruct L as (K7 & Room & Lim & EP2 & R & HU & HK).
 destruct (lin3ex6u_c_x06_w_i27_life.irr_touch n d2 W U K FbN tail (rowsUp 0 m) (dsc m) (baseT m) (3*4^m-3) z y0 p y v mid
   ltac:(rewrite EN;exact (conj K7 (conj Room (conj Lim (conj EP2 (conj R (conj HU HK)))))))
   Rd O St (linkedC_less _ _ _ _ 9 1 ltac:(lia) (tower_linked m T' m 0 ltac:(lia))) (tower_bottom m T' EP2)
   ltac:(rewrite EN;intros i Hi;apply (tower_clock m T');lia) RA Sp LA NS
   ltac:(rewrite EF;exact Pay) Far) as (w & y1 & g & dst & Run & Far2 & O2 & St2 & Pr & Pres & Rd2 & Lo & Hi).
 rewrite EF in Far2,Lo. rewrite EN in Far2,O2,Rd2.
 assert (EH:dbHeight (dP (dsc m)) p=farE e C (S (S m))-1).
 { rewrite <-EF. unfold dbHeight,lin3e371_end.endHeight,lin3e242_limit.finalSize. lia. }
 rewrite EH in Pr.
 assert (ED:2*S (thirdDate (3*4^m-3))+2+8*4^m=2*S (thirdDate (3*4^m-3+4^m))+2) by (unfold thirdDate;lia).
 rewrite ED in Far2,Rd2.
 exists g,dst. split;[exact Run|]. split;[|exact (conj Lo Hi)].
 exists w,y1. eexists. exact (conj Far2 (conj O2 (conj St2 (conj Pr (conj Pres Rd2))))).
Qed.
Theorem irr_growth FbN tail res f m0 y (mid:Q*tape) :
 let M:=ka-6 in
 m0<=M -> (forall j, m0<=j<M -> lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (3*4^j-3) (9*4^j) /\ towerOK j) ->
 lin3ex6u_c_x06_w_i27_life.lineOK n d2 W U K (3*4^M-3) (4^M) -> towerOK M -> ka<=5*P0K ka ->
 creditAt res e f -> irrBand n res -> gapOK f m0 y ->
 irrGrown FbN tail m0 y mid ->
 exists g (dst:Q*tape), mid -[tm]->* dst /\ irrTouched FbN tail M g dst /\
  (Z.of_nat f-32*p4 (farE e C (ka-4))<=Z.of_nat g)%Z /\ g<=f.
Proof.
 intros M HM H LM TM HP Cr Band GO G.
 pose proof (lin3i25_sizes.exit_ten n) as E10.
 assert (K7:7<=ka) by exact (proj1 (proj1 LM)).
 assert (EM:ka-4=S (S M)) by (unfold M;lia).
 unfold irrBand in Band. rewrite EM in Band. rewrite EM.
 pose proof (farE_step e C (S M) ltac:(lia)) as FS. pose proof (farX_step e C (S M) ltac:(lia)) as XS.
 destruct (irr_grow_run FbN tail res f (M-m0) m0 y mid
   ltac:(intros j Hj;apply H;lia) ltac:(unfold M;lia) Cr
   ltac:(replace (m0+(M-m0)) with M by lia;lia) GO G) as (g1 & c1 & Run1 & G1 & (Lo1 & Hi1)).
 replace (m0+(M-m0)) with M in G1,Lo1 by lia.
 assert (X0:exitSize n<=farX e C (S M)) by (pose proof (farE_low e C (S M));lia).
 destruct (pay_step res f _ (farE e C (S (S M))) g1 X0 ltac:(lia) Band Cr Lo1) as (PS & PS2).
 destruct (irr_touch_top FbN tail M g1 c1 LM TM ltac:(unfold M;lia) PS G1) as (g & dst & Run2 & G2 & Lo & Hi).
 exists g,dst. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. split;[exact G2|]. lia.
Qed.
End Tower.
