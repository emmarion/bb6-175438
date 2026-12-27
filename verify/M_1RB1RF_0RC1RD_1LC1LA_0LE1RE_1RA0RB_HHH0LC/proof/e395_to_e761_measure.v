(* 7 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 Helper.
From L3 Require Import c0_to_c0_closure d0_to_e12_ret d26_to_e65_const e106_to_e194_cut e109_to_e112_eb e12_to_e17_bval e19_to_e21_chk
 e22_aend_to_aend e22_to_e55_even e25_to_e74_c0 e26_to_e485_digits e29_to_e67_alg e36_to_e78_old e50_to_e87_run e55_to_e63_step e56_to_e57_ev
 e67_to_e72_word e72_to_e74_stk e72_to_e76_stop e74_to_e196_spill e77_to_perf_ta e93_to_e612_life e94_to_e109_gh e98_to_e130_ind.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e395_join.
Import List lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_any lin3e50_sweep lin3e96_ind lin3e35_kap lin3e56_memo
 lin3e63_step lin3e36_res lin3e109_gh lin3e16_res lin3e21_res lin3e35_hcr lin3e36_resK lin3e72_ind lin3e29_chain lin3e23_seq lin3e65_lock lin3e95_odd
 lin3e106_ea lin3e77_real lin3e98_inst lin3e109_alt lin3e72_join lin3e76_gap lin3e76_res lin3e109_cst lin3e51_wakef lin3e94_trunc lin3e91_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition wakeCost m Fb0 :=
  let m0:=S m in let l:=seqL m in let ka:=(m0+2)%nat in let p:=lp l in let P0:=P0K ka in
  let nn:=(lin3e63_step.kOf l-i0K ka-1)%nat in
  let Gs:=Z.to_N (cUA (lc l)+zA (lp l) (lc l) (lgA l) (lgB l) (lin3e63_step.kOf l)) in
  let Fbs:=FbQ p (lc l) (KfL p) ka (lgA l) (lgB l) 0 Fb0 (lin3e63_step.kOf l) in
  let q:=(4*p+11)%nat in
  WkGen (Z.to_N (cntZ p (KfL p) Gs Fbs)+3) (cellsW (ZfO m0 l Fb0))
     1 (N.to_nat (gapEnd ka nn 4)) P0 (2*p+5) q +
  gOf ka nn + hOf ka nn.
Theorem measured_join m Fb0 n Gx objs R cf : Nat.even m = true ->
  let m0 := S m in let l := seqL m in
  let ka := (m0 + 2)%nat in let p := lp l in let P0 := P0K ka in let nn := (lin3e63_step.kOf l - i0K ka - 1)%nat in
  let na := nk P0 (dK ka) (G0K ka) nn in let Wa := Wk P0 (dK ka) (G0K ka) nn in
  let V := VO m0 l Fb0 in let q := (4 * p + 11)%nat in let b := Z.of_N (bneed P0) in
  let g := gOf ka nn in let h := hOf ka nn in let I := V - (g - b) in
  (1 <= n)%nat ->
  TrS ka nn n Gx objs R (resN (LOd m0 l Fb0) [(na, Wa)]) cf ->
  exists X n1, okG X /\ length X = S q /\ Ew X = 4 * I + 28 - h + h mod 4 /\
    Z.of_N n1 + Z.of_N (cellsW X) + h mod 4 = wakeCost m Fb0 /\
    progress tm cf (rden (FE (S q) t1, idx X, n1) (Lpin m) ([S0]^^(Z.to_nat (h mod 4)) *> rrOf ka nn n Gx objs R)).
Proof.
  intros Em m0 l ka p P0 nn na Wa V q b g h I Hn1 HI.
  assert (Ho : Nat.odd m0 = true) by (unfold m0; rewrite Nat.odd_succ; exact Em).
  assert (Hm : (1 <= m0)%nat) by (unfold m0; lia).
  pose proof (memo_seq_closed m) as HR. fold l m0 in HR.
  destruct (odd_premises m0 l Hm Ho HR Fb0) as (N4 & G1 & G2 & G3 & G4 & G5 & G6 & _).
  fold ka p P0 nn V q b g h I in N4, G1, G2, G3, G4, G5, G6.
  pose proof HR as (_ & HN & HL & _). destruct (fits_odd m0 l Hm HN HL Ho) as (FT & _).
  assert (Hk : (3 <= ka)%nat) by (unfold ka; (clear - Hm m0;lia)).
  assert (Hb0 : 0 <= b) by (unfold b; lia).
  destruct (trs_shape ka nn Hk FT n Gx objs R _ cf N4 Hn1 ltac:(fold g; (clear - G1 G2 N4 P0 b g ka l nn p q;lia)) ltac:(fold h; (clear - G5 N4 h ka l nn p q;lia)) HI) as (Ktop & r0 & -> & HK & HZ).
  set (rr := rrOf ka nn n Gx objs R) in *. fold g h P0 in HZ.
  pose proof (ea_odd_exact m0 l Fb0 Ktop [Tp] r0 (Z.to_nat g) (Z.to_nat h) rr Hm Ho HR) as EC. cbv zeta in EC.
  fold ka P0 nn na Wa p q in EC. fold (VO m0 l Fb0) in EC. fold V in EC.
  assert (Eb : Z.of_nat (N.to_nat (bneed P0)) = b) by (unfold b; (clear - P0;lia)).
  assert (Egb : Z.of_nat (Z.to_nat g - N.to_nat (bneed P0)) = g - b) by (clear - G1 Hb0 Eb;lia).
  rewrite Egb in EC. rewrite !Z2Nat.id in EC by (clear - G1 G5 Hb0;lia).
  specialize (EC HK eq_refl HZ ltac:(clear - Eb Egb G1 G2 G5 N4 P0 b g h ka l nn p q;lia)).
  assert (M4 : ((Z.to_nat g - N.to_nat (bneed P0)) mod 4 = 1)%nat).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mod, Egb. exact G2. }
  specialize (EC M4 G3 G4 ltac:(clear - Egb G1 G2 G5 N4 P0 b g h ka l nn p q;lia) G6).
  destruct EC as (X & n1 & A0 & A1 & A2 & A3 & Len & A4). exists X, n1. split; [exact A0|]. split; [exact A1|].
  assert (Em4 : Z.of_nat (Z.to_nat h mod 4) = h mod 4) by (rewrite Nat2Z.inj_mod, Z2Nat.id by (clear - G5 N4 h ka l nn p q;lia); reflexivity).
  rewrite Em4 in A3,Len. split; [exact A3|]. split.
  { rewrite Len. rewrite Z.sub_add. unfold wakeCost. cbv zeta. reflexivity. }
  replace (Z.to_nat (h mod 4)) with (Z.to_nat h mod 4)%nat by (clear - Egb Em4 G1 G2 N4 P0 b g h ka l nn p q;lia).
  unfold Lpin. rewrite <- (leftO m Em). exact A4.
Qed.
End lin3e395_join.

Module lin3e395_band.
Import Lia Individual62 ES_v3 lin3b1_jump lin3s7_blk lin3e82_word lin3e107_cfold List Arith NArith ZArith Bool lin3e136_gap lin3e130_ind lin3e56_memo
 lin3e72_ind lin3e395_join lin3e93_sweep ListNotations.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition initial_width m fb :=
 wakeCost m fb + 6 * Z.of_nat (S (4*lp (seqL m)+11)) + 9.
Lemma measured_width m fb X n h :
  length X=S (4*lp (seqL m)+11) -> 0<=h ->
  Z.of_N n + Z.of_N (cellsW X) + h = wakeCost m fb ->
  Z.of_nat (N.to_nat n+clS (sEA m fb) X+N.to_nat (Z.to_N h))=initial_width m fb.
Proof.
 intros A B E. unfold clS,sEA. cbv zeta. rewrite cl_P by (discriminate || reflexivity).
 change (hc []) with 0%nat. change (tlen (kT K1)) with 1%nat.
 unfold initial_width. rewrite A. lia.
Qed.
End lin3e395_band.

Module lin3e761_count.
Import lin3s7_blk lin3e22_fam lin3e29_chain lin3e35_cst lin3e17_law lin3e22_aend.
Local Opaque lin3e35_kap.P0K.
Lemma counter_upper p K G g : (1<=p)%nat ->
 Z.of_N G<=32*4^Z.of_nat p -> Z.of_N g<=65536*16^Z.of_nat p+4 ->
 Z.of_N (Z.to_N (lin3e29_chain.cntZ p K G g)+3)<=
 65536*16^Z.of_nat p+64*4^Z.of_nat p+3*Z.of_nat p+32.
Proof.
 intros H A B. unfold lin3e29_chain.cntZ.
 rewrite (absQ_G p _ H).
 pose proof (lin3e35_cst.cellsW_le (wFresh (S p))) as W.
 unfold wFresh in W. rewrite blkN_length in W. unfold wFresh.
 pose proof (lin3e17_law.qK_closed (p-1)) as Q.
 replace (S (S (p-1))) with (S p) in Q by lia.
 pose proof (lin3e17_law.LpN_Z p) as L.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in Q,L by lia.
 pose proof (Z.pow_nonneg 16 (Z.of_nat p) ltac:(lia)).
 pose proof (Z.pow_nonneg 4 (Z.of_nat p) ltac:(lia)). lia.
Qed.
End lin3e761_count.

Module lin3e761_gap.
Import lin3b1_jump lin3e21_chk lin3e35_kap lin3e36_res lin3e36_resK lin3e21_res lin3e21_pass lin3e77_real lin3e17_law.
Local Opaque lin3e56_memo.lp P0K lin3e65_const.aL.
Lemma gap_upper ka nn : (3<=ka)%nat -> fitsK ka nn ->
 Z.of_N (gapEnd ka nn 4)<=32*4^Z.of_nat (P0K ka)+10.
Proof.
 intros Hk Hfit. pose proof (resB_ok ka nn Hk Hfit) as HB.
 destruct (resB_parts _ _ _ _ _ _ _ _ HB) as (HP & HC & HG0 & Hdiv & Hmax & Hlt & Hwin & _).
 destruct (res_pass _ _ _ _ _ (kcK ka) HP HC HG0 Hdiv Hmax Hlt Hwin nn (le_n _)) as (_ & _ & R & _).
 set (p:=P0K ka) in *.
 pose proof (lin3e17_law.LpN_Z (S p)) as A. pose proof (lin3e17_law.LpN_Z p) as B.
 rewrite LpN_eq,!Nat2Z.inj_succ in A. rewrite !Z.pow_succ_r in A by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in B by lia.
 rewrite <-N_nat_Z,<-gapEnd_nat. unfold nk,lin3e21_pass.s0N.
 fold p. clear - A B R. lia.
Qed.
End lin3e761_gap.

Module lin3e761_input.
Import lin3e23_seq lin3e29_chain lin3e56_memo lin3e63_step lin3e65_tp lin3e65_lock lin3e69_seq lin3e71_step lin3e69_stop lin3e76_odd lin3e95_odd.
Local Opaque lp lin3e35_kap.P0K lin3e65_const.aL.
Lemma input_bounds m l fb : (1<=m)%nat -> Nat.odd m=true -> RealL m l ->
 let p:=lp l in let k:=lin3e63_step.kOf l in
 let G:=Z.to_N (cUA (lc l)+zA p (lc l) (lgA l) (lgB l) k) in
 let g:=FbQ p (lc l) (KfL p) (m+2) (lgA l) (lgB l) 0 fb k in
 Z.of_N G<=32*4^Z.of_nat p /\ Z.of_N g<=65536*16^Z.of_nat p+4.
Proof.
 intros H O R p k G g.
 destruct (wJ_odd m l H O R fb) as (r & M & _ & _ & _ & _ & Y).
 fold p k G g in Y.
 pose proof R as (_ & HN & HL & _).
 pose proof (y_odd m l H HN HL O) as B.
 pose proof (kOf_ge2 m l H HN HL) as K.
 unfold lin3e65_tp.GsL in B. fold p k in B,K. replace (S (Nat.pred k)) with k in B by lia. fold G in B.
 assert (T:0<=TsZ p (KfL p) G).
 { pose proof (lev_am m l H HN HL).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (S p)) ltac:(lia)).
   pose proof (Z.pow_nonneg 16 (Z.of_nat k) ltac:(lia)). lia. }
 split.
 - destruct (EvF_lv m l H HN HL) as [E _].
   pose proof (lev_L4 m l H HN HL) as L. pose proof (lev_am m l H HN HL).
   fold p in E,L. unfold TsZ in T. rewrite E,L in T.
   rewrite !Nat2Z.inj_succ,!Z.pow_succ_r in T by lia. lia.
 - unfold YsZ in Y.
   pose proof (EvES15 p (TsZ p (KfL p) G+2)) as E.
   assert (U:0<=1920*4^Z.of_nat p*(TsZ p (KfL p) G+2)).
   { apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|lia]. }
   pose proof (Z.pow_nonneg 16 (Z.of_nat p) ltac:(lia)). clear - Y E U H0. lia.
Qed.
End lin3e761_input.

Module lin3e761_tokens.
Import lin3e109_poly.
Lemma polynomial_bound x f a w :
 1<=f -> 16*f<=x -> 5<=a -> 3*a+1<=x -> x<=w ->
 g75 65536 x f a <= 10^30*w^4 /\ H0 65536 x f a <= 10^30*w^4.
Proof.
 intros F X A B W.
 assert (P:x^4<=w^4) by (apply Z.pow_le_mono_l;lia).
 assert (L:x<=x^2) by (clear - A B W; nia).
 assert (M:x*f<=x^2) by nia.
 assert (N:x^2<=x^4) by (apply Z.pow_le_mono_r;lia).
 assert (R:0<=x^3) by (apply Z.pow_nonneg;lia).
 assert (S0:0<=x^3*f) by (apply Z.mul_nonneg_nonneg;lia).
 assert (U:0<=x^2*f) by (apply Z.mul_nonneg_nonneg;(first [clear - A B F; lia | clear - A B; lia | clear - F; lia | lia])).
 assert (V:0<=x^2*a) by (apply Z.mul_nonneg_nonneg;(first [clear - A B; lia | clear - A; lia | lia])).
 assert (Y:0<=x*f) by (apply Z.mul_nonneg_nonneg;(first [clear - A F R; lia | clear - A R; lia | clear - F; lia | lia])).
 rewrite g75_o,H0_o.
 set (xf:=x*f) in *. set (y:=x^3*f) in *. set (z:=x^2*f) in *.
 set (r:=x^2*a) in *. set (t:=x^2) in *. set (u:=x^3) in *.
 set (v:=x^4) in *. set (d:=w^4) in *. clearbody xf y z r t u v d.
 split;lia.
Qed.
End lin3e761_tokens.

Module lin3e761_measure.
Import lin3e29_chain lin3e56_memo lin3e35_cst lin3e72_ind lin3e72_join lin3e95_odd lin3e106_ea lin3e395_join lin3e395_band lin3e109_num lin3e761_count
 lin3e761_gap lin3e761_input lin3e761_tokens.
Local Opaque lp seqL lin3e35_kap.P0K lin3e65_const.aL.
Lemma width_parts m fb : Nat.even m=true ->
 let p:=lp (seqL m) in let v:=4^Z.of_nat p in
 initial_width m fb <=
 65536*16^Z.of_nat p+64*v+100*Z.of_nat p+256+
 32*4^Z.of_nat (2*p+3)+2*10^30*v^4.
Proof.
 intros H p v.
 set (l:=seqL m) in *. set (k:=S m).
 assert (Ho:Nat.odd k=true) by (unfold k;rewrite Nat.odd_succ;exact H).
 assert (Hm:(1<=k)%nat) by (unfold k;lia).
 pose proof (memo_seq_closed m) as HR. fold k l in HR.
 destruct (ro_basic k l Hm Ho HR) as
  (Pa & A & K & E & F & X & B & _ & _ & _ & Fit & _ & P & _).
 pose proof (ro_g k l Hm Ho HR) as T. pose proof (ro_h k l Hm Ho HR) as U.
 pose proof (gap_upper (k+2) _ ltac:(unfold k;lia) Fit) as L.
 destruct (input_bounds k l fb Hm Ho HR) as [G1 G2].
 destruct (spec_odd k l Hm Ho HR fb) as (_ & _ & _ & Size & _).
 pose proof (lin3e35_cst.cellsW_le (ZfO k l fb)) as Cells. rewrite Size in Cells.
 unfold initial_width,wakeCost. cbv zeta. fold k l p.
 fold p in Pa. assert (Pos:(1<=p)%nat) by (clear - Pa A;lia).
 match goal with |- context [lin3e29_chain.cntZ p ?key ?G ?g] =>
   pose proof (counter_upper p key G g Pos G1 G2) as C end.
 fold p in E,P,Cells. fold v in E. destruct (polynomial_bound _ _ _ v F X A B ltac:(clear - A E X k l p v;lia)) as [J D].
 unfold WkGen. rewrite N_nat_Z. rewrite P in L|-*. fold p in L|-*.
 pose proof (lin3e35_cst.kapG_le 2 (2*p+3)) as Cap.
 clear - T U J D L Cells C Cap. unfold v in *. lia.
Qed.
End lin3e761_measure.
