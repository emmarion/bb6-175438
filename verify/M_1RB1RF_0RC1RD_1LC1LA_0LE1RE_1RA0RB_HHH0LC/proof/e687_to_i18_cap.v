(* 9 former files, each a module of its old name. *)
From L3 Require lin3e106_ea.
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import c4_to_e30_gen d0_to_e18_cycle e101_to_i18_meter e122_to_i44_rear e15_to_e17_bval e21_to_e196_balance e22_aend_to_aend e22_to_e57_ev
 e235_to_x75_room e242_to_f44_endv e25_to_e67_next e318_to_i23_rows e35_to_e702_origin e38_to_e239_charge e39_to_w48_pow e56_to_e71_step e56_to_e84_odd
 e63_to_e72_lev e77_to_e98_inst e84_to_e734_frozen e89_to_e493_accept.
From L3 Require lin3e618_range lin3e742_level.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e687_range.
(* The predecessor of row i is always three plus i steps from PK.
   At i=0 this counts the third row just before the first contact. *)
Import lin3e20_zone lin3e35_kap lin3e38_lvl lin3e41_tow lin3e584_plan lin3e584_row lin3e684_depth.
Local Open Scope nat_scope.
Local Opaque P0K altitude.
Lemma parent_floor k i : 128*P0K k+296<=PL k (3+i).
Proof.
 induction i as [|i IH].
 - cbn [PL Nat.add]. unfold Pnx,PK. lia.
 - change (PL k (3+S i)) with (Pnx (PL k (3+i))).
   unfold Pnx. lia.
Qed.
Lemma contact_price k i :
 dP (profile k i)=Pnx (PL k (3+i)) /\
 altitude k i+3*P0K k=2*dP (profile k i)+i+1.
Proof. rewrite price_at. exact (conj eq_refl (altitude_line k i)). Qed.
End lin3e687_range.

Module lin3e762_size.
Import lin3e41_tow lin3e20_zone lin3e35_kap lin3e584_row lin3e605_split lin3e584_plan lin3e631_shape lin3e626_kind lin3e92_crossz lin3e687_range
 lin3e618_range lin3e628_ratio.
Local Open Scope nat_scope.
Local Opaque altitude P0K.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem shifted_budget k i bare j rho :
 i+6<=k -> j<=sizeLimit bare (altitude k i) ->
 widthBudget (nextKind (Swept bare) rho)
  (nextSize (Swept bare) j (altitude k i) rho)
  (S (Pnx (dP (profile k i)))) k.
Proof.
 intros K J. assert (L:k<=P0K k).
 { pose proof (lK_lin k ltac:(lia)). change (k<=N.to_nat (23*lK k+4)). lia. }
 destruct (contact_price k i) as [A B]. pose proof (parent_floor k i).
 unfold sizeLimit in J. unfold Pnx in A.
 unfold widthBudget,stableSize,nextKind,nextSize,Pnx.
 destruct ic,bare;cbn [farSize] in *;
   destruct (Nat.eqb rho _);cbn [slack];
   try (destruct (Nat.eqb rho 1));repeat split;try trivial;lia.
Qed.
End Far.
End lin3e762_size.

Module lin3e761_count.
Import lin3s7_blk lin3e22_fam lin3e29_chain lin3e35_cst lin3e17_law lin3e22_aend.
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
Local Opaque P0K.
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
Local Opaque lp.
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
Local Opaque lp seqL.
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

Module lin3e761_width.
Import lin3e56_memo lin3e72_ind lin3e395_band lin3e761_measure.
Local Opaque lp seqL.
Lemma absorb_width n : 0<=n ->
 65536*16^n+64*4^n+100*n+256+32*4^(2*n+3)+2*10^30*(4^n)^4
 <=4^(4*n+60).
Proof.
 intro N.
 assert (A:n<4^n) by (apply Z.pow_gt_lin_r;lia).
 assert (B:4^n<=4^(4*n)) by (apply Z.pow_le_mono_r;lia).
 assert (C:16^n<=4^(4*n)).
 { change 16 with (4^2). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;lia. }
 rewrite <-Z.pow_mul_r by lia. rewrite (Z.mul_comm n 4).
 rewrite (Z.pow_add_r 4 (4*n) 60), (Z.pow_add_r 4 (2*n) 3) by lia.
 assert (D:4^(2*n)<=4^(4*n)) by (apply Z.pow_le_mono_r;lia).
 set (w:=4^(4*n)) in *. set (v:=4^(2*n)) in *. set (u:=4^n) in *. set (q:=16^n) in *.
 clearbody w v u q. lia.
Qed.
Theorem odd_width m fb : Nat.even m=true ->
 initial_width m fb<=4^(4*Z.of_nat (lp (seqL m))+60).
Proof.
 intro E. refine (Z.le_trans _ _ _ (width_parts m fb E) _).
 cbv zeta. rewrite Nat2Z.inj_add,Nat2Z.inj_mul.
 apply absorb_width. lia.
Qed.
End lin3e761_width.

Module lin3i18_cap.
Import lin3e35_kap lin3e56_memo lin3e72_ind lin3e221_loop lin3e584_plan lin3e687_range lin3e742_level lin3e93_sweep.
Local Opaque seqL lp P0K altitude.
Lemma alt_low k z : (13*P0K k+17+z<=altitude k z)%nat.
Proof.
 destruct (contact_price k z) as [E A]. pose proof (parent_floor k z).
 unfold lin3e20_zone.Pnx in E. lia.
Qed.

(* One bound covers the odd and even starts, including depth zero. *)
Lemma meter_limit m i j : j<=6*Z.of_nat (lp (seqL m))+60 ->
 4^j<=p4 (altitude (level m) i-7).
Proof.
 intro B. rewrite p4_eq. apply Z.pow_le_mono_r;[lia|].
 pose proof (level_price m). pose proof (alt_low (level m) i). lia.
Qed.
Theorem start_cap_level m b i : Nat.odd m=true ->
 lin3i08_pass.startMeter m b<=p4 (altitude (level m) i-7).
Proof.
 intro H. refine (Z.le_trans _ _ _ (lin3i18_meter.start_cap m b H) _). apply meter_limit. lia.
Qed.
Theorem width_cap_level m b i : Nat.even m=true ->
 lin3e395_band.initial_width m b<=p4 (altitude (level m) i-7).
Proof.
 intro H. refine (Z.le_trans _ _ _ (lin3e761_width.odd_width m b H) _). apply meter_limit. lia.
Qed.
End lin3i18_cap.
