(* 15 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c1_to_e25_sim c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret
 d26_to_e65_const d27_to_e65_tail d40_to_r20_jumpc e101_to_e121_lev e106_to_e194_cut e115_to_e362_gate e116_to_e208_marker e126_to_e402_gate
 e12_to_e17_bval e131_to_e197_turn e17_to_f74_low e196_to_e205_collision e197_bounds_to_dash e197_to_e213_contact e22_to_e122_dig e22_to_e55_even
 e23_to_e56_k5 e25_to_e74_c0 e26_to_e485_digits e27_to_xv8_fall e30_to_e40_chk e36_to_e78_old e48_to_e88_norm e51_to_e93_frz e52_to_e53_q3
 e56_to_e57_ev e67_to_e72_word e72_to_e74_stk e72_to_e76_stop e74_to_e196_spill e74_to_e84_seq e76_to_e121_irr e77_to_perf_ta e82_to_e90_run
 e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor e93_to_e612_life.
From L3 Require lin3e108_l1s lin3e200_scale lin3e57_e3 perf04_lp.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e84_i3.
Import lin3e53_e3 lin3e57_fun lin3e57_d3 lin3e74_rec lin3e84_seq lin3perf_ta.
Lemma cF3_eq : cFS 1 = Z.of_N h3_cF.
Proof. destruct (lin3e72_join.memo_seq_closed 1) as (_ & HN & HL & _). rewrite (cFS_even 1 eq_refl), (tAzE_short 2 _ (le_n 2) eq_refl HN HL), seq1_eq. apply Z.eqb_eq. vm_cast_no_check (eq_refl true). Qed.
Local Open Scope N_scope.
End lin3e84_i3.

Module lin3e96_inst.
Import lin3b1_jump lin3d24_leftend lin3e72_ind lin3e56_k5 lin3e53_e3 lin3r_round lin3k_phi lin3e56_memo lin3e84_seq lin3e91_sweep lin3e96_ind.
Local Open Scope Z_scope.
Lemma lp2_lv5 : lp (seqL 2) = lp lv5.
Proof. rewrite perf04_lp.lp3_eq. reflexivity. Qed.
Lemma e3_Fb0 : Fb0of 1 (lin3e53_e3.e3_mp0 - 2) = lin3e53_q3d.q3_Fb.
Proof.
  pose proof lin3e57_e3.e3_gap57 as Hg. rewrite Fb0of_eq. rewrite lin3e84_i3.cF3_eq.
  replace (Z.to_N (Z.of_N (lin3e53_e3.e3_mp0 - 2) - Z.of_N lin3e57_d3.h3_cF)) with (lin3e53_e3.e3_mp0 - 2 - lin3e57_d3.h3_cF)%N by lia.
  exact lin3e57_e3.e3_fb57.
Qed.
End lin3e96_inst.

Module lin3e121_ind.
Import Znumtheory Zpow_facts lin3r_rules lin3d38_level0 lin3e17_val lin3e22_chk lin3e23_body lin3e56_memo lin3e72_ind lin3e74_run lin3e23_end
 lin3e84_seq lin3e91_sweep lin3e72_join lin3e96_ind lin3e91_chain lin3e112_cls lin3e112_join lin3e91_irr lin3e121_c0 lin3e121_irr lin3e121_lev.
Local Open Scope Z_scope.
Notation costS n a q := (c0cost (lp (seqL (S n))) q (lin3e23_end.x0N (S (S n) + 2)) (Fb0of n a)).
Notation PbS n q := (2 * lp (seqL (S n)) + 5 + q)%nat.
Definition IrrL (n : nat) (a : N) (f : far) : Prop :=
  match f with
  | FarE P q g =>
      cFS n <= Z.of_N a /\ (4 <= q)%nat /\
      Z.of_N (Fb0of n a - 4) + 4 ^ Z.of_nat q + 16 ^ Z.of_nat (lp (seqL (S n))) <= EvEK (lp (seqL (S n))) (lin3e23_end.x0N (S (S n) + 2)) /\
      (4100 <= Fb0of n a)%N /\ ((Fb0of n a - 4) mod 4 <= 2)%N /\
      costS n a q <= Z.of_nat g
  | _ => False
  end.
Notation costL m Fb1 := (costS m (aEBN m Fb1) (S (qE m))).
Theorem eb_IrrL m Fb1 (a : N) P gg : Nat.even m = false -> a = aEBN m Fb1 ->
  costL m Fb1 <= Z.of_nat gg -> IrrL m a (FarE P (S (qE m)) gg).
Proof.
  intros Em -> Hc. destruct (eb_far m Fb1 Em) as (F1 & F2 & F3 & F4). cbv zeta in F1, F2, F3, F4.
  cbn [IrrL]. split; [exact F3|]. split; [lia|]. split; [exact F4|]. split; [exact F1|]. split; [rewrite F2; lia|exact Hc].
Qed.
Lemma costL_pos m Fb1 : Nat.even m = false -> 0 < costL m Fb1.
Proof.
  intro Em. destruct (eb_far m Fb1 Em) as (_ & _ & _ & F4). cbv zeta in F4.
  apply c0cost_pos.
  exact (irr_size (S (S m)) (seqL (S m)) ltac:(lia) (memo_seq_closed (S m)) (na_seq (S m)) _ _ F4).
Qed.
End lin3e121_ind.

Module lin3e200_size.
Import Individual62 lin3d27_death lin3e35_kap lin3e84_seq lin3e96_ind lin3e137_cnt lin3b1_jump lin3e17_val lin3e17_law lin3e197_turn lin3e197_bounds
 lin3e197_dash lin3e72_ind lin3e69_lci lin3e65_const lin3e121_lev lin3e79_room lin3e22_chk lin3e76_gap lin3e74_c0 lin3e91_irr lin3e48_abse
 lin3e72_join lin3e112_cls lin3e69_seq lin3e56_memo lin3e74_run lin3e74_cyc lin3e200_scale lin3e112_join.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma sum_bound q : Z.of_N (sumN (dtsN q)) <= 3 * 4^Z.of_nat q.
Proof.
 induction q;[cbn;lia|]. cbn [dtsN sumN]. rewrite lin3e0_fastphi.LpF_eq.
 pose proof (lin3e17_law.LpN_Z q) as H.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r in H |- * by lia. lia.
Qed.
Lemma upper t q e b : (q=t+2)%nat -> b>=0 ->
 absI (e-b) (dtsN q) <= 16 * 4^Z.of_nat t * e + 32 * 4^Z.of_nat t.
Proof.
 intros Q B. rewrite absI_aff,dtsN_length. pose proof (absI_dts q) as D.
 pose proof (Z.pow_nonneg 16 (Z.of_nat q) ltac:(lia)).
 pose proof (Z.mul_nonneg_nonneg (4^Z.of_nat q) b (Z.pow_nonneg 4 (Z.of_nat q) ltac:(lia)) ltac:(lia)).
 assert (E:4^Z.of_nat q=16*4^Z.of_nat t).
 { rewrite Q,Nat2Z.inj_add,Z.pow_add_r by lia. rewrite Z.mul_comm. reflexivity. }
 rewrite E in *. rewrite Z.mul_sub_distr_l. lia.
Qed.
Definition base n := 4^Z.of_nat (lp (seqL (S n))).
Lemma facts n :
 let t := lp (seqL (S n)) in let x := base n in
 1000000<=x /\ 3*Z.of_nat t+1<=x /\
 P0K (S (S n)+2)=(2*t+3)%nat /\ S (qE n)=(t+2)%nat.
Proof.
 intros t x. destruct (memo_seq_closed (S n)) as (_ & A & B & _).
 split; [apply (P4_big (S (S n)) (seqL (S n)) ltac:(lia) A B)|].
 split;[apply lin3e137_cnt.pow4_lin|].
 split;[apply (P0K_real (S (S n)) (seqL (S n)) ltac:(lia) A B)|unfold t;rewrite lp_S;lia].
Qed.
Lemma square t : 16^Z.of_nat t = 4^Z.of_nat t * 4^Z.of_nat t.
Proof. now rewrite <- Z.pow_mul_l. Qed.
Lemma narrow n b :
 let t := lp (seqL (S n)) in let q:=S (qE n) in let x:=base n in
 Z.of_N (b-4)+4^Z.of_nat q+16^Z.of_nat t <= EvEK t (lin3e23_end.x0N (S (S n)+2)) ->
 100*(x*x) <= gDeath (S (S n)) (seqL (S n)) b (dtsN q) <= 80000*(x*x)*x.
Proof.
 intros t q x H.
 set (m:=S (S n)). set (l:=seqL (S n)). set (p:=P0K (m+2)).
 assert (M:(1<=m)%nat) by (unfold m;lia).
 pose proof (memo_seq_closed (S n)) as R.
 pose proof (na_seq (S n)) as N.
 destruct (facts n) as (X & L & P & Q). fold m in P. fold q t p x in X,L,P,Q.
 pose proof (absI_big m l M R b q ltac:(lia) H) as U.
 destruct (EV0_bd m l M R N) as [_ F].
 pose proof (EV0_15 m l M R N) as E.
 destruct R as (_ & A & B & _).
 pose proof (lev_pa m l M A B) as T.
 fold l in t. fold t in E,U,T,F.
 rewrite (square t) in E,U,H. unfold base in x; fold l t in x;fold x in E,U,H,F.
 set (e:=EvEK t (lin3e23_end.x0N (m+2))) in *.
 pose proof (upper t q e (Z.of_N (b-4)) Q ltac:(lia)) as V. fold x in V.
 pose proof (sum_bound q) as D.
 assert (Y:4^Z.of_nat q=16*x).
 { rewrite Q,Nat2Z.inj_add,Z.pow_add_r by lia. rewrite Z.mul_comm. reflexivity. }
 rewrite Y in D,H.
 pose proof (LpN_Z t) as I. rewrite Nat2Z.inj_succ,Z.pow_succ_r in I by lia. fold x in I.
 pose proof (KdU_bnd p ltac:(rewrite P;lia)) as J.
 pose proof (LpN_Z p) as K.
 replace (Z.of_nat (S p)) with (4+(Z.of_nat t+Z.of_nat t)) in K by lia.
 rewrite !Z.pow_add_r in K by (clear - Q T m q t;lia). change (4^4) with 256 in K. fold x in K.
 pose proof (Kd_nonneg p) as W.
 assert (O:0<=lin3d25_comp.Uout p).
 { rewrite <- lin3d25_window.UoN_eq. unfold lin3d25_window.UoN. clear - p;lia. }
 apply (sandwich (Z.of_nat t) (aL m) x e (EvEK t (lin3e23_seq.xqN (m+2) 0))
    (Z.of_N b) (absI (e-Z.of_N (b-4)) (dtsN q)) (Z.of_N (sumN (dtsN q)))
    (Z.of_N (LpN t)) (Kd p+lin3d25_comp.Uout p)); try assumption.
 all: try (clear - J K;lia).
 all: try (clear - L;lia).
 all: try (clear - W O;lia).
 all: try (clear - D;lia).
 all: try (clear;unfold aL; lia).
 - fold m e in H. clear - H X. assert (0<=x*x) by (apply Z.mul_nonneg_nonneg;lia). lia.
 - unfold gDeath,Fb1I,LN_. rewrite dtsN_length. fold t p e m l. clear - Q. lia.
Qed.
Theorem short_irr n Fb1 G gd :
 Nat.even n = false ->
 let p:=P0K (S (S n)+2) in let x:=base n in
 permit p G ->
 Z.of_nat gd=gDeath (S (S n)) (seqL (S n)) (Fb0of n (aEBN n Fb1)) (dtsN (S (qE n))) ->
 (12*wide p<=gd)%nat /\ Z.of_nat gd+100*x<afterE p G.
Proof.
 intros E p x H B.
 destruct (facts n) as (X & L & P & Q). fold x p in X,L,P.
 destruct (eb_far n Fb1 E) as (_ & _ & _ & F).
 destruct (narrow n (Fb0of n (aEBN n Fb1)) F) as [D U]. fold x in D,U.
 rewrite <- B in D,U. clear B F Q.
 split.
 - unfold wide. pose proof (Z.mul_le_mono_nonneg_r 1 x x ltac:(lia) ltac:(lia)). lia.
 - destruct (shrink_info p G H) as (_ & R & I).
   assert (A:4^Z.of_nat (p-1)=16*(x*x)).
   { replace (p-1)%nat with (2+(lp (seqL (S n))+lp (seqL (S n))))%nat by lia.
     rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia. reflexivity. }
   rewrite A,R in I. fold (afterI p G) in I.
   pose proof (absI_dts (p-1)) as J. rewrite square,A in J.
   apply Z.le_lt_trans with (80000*(x*x)*x+100*x);[lia|].
   apply (wide_scale x (afterI p G) _ (absI 0 (dtsN (p-1))) X ltac:(lia) J).
   unfold afterE. rewrite absI_aff,dtsN_length,A. reflexivity.
Qed.
End lin3e200_size.

Module lin3e201_apply.
Import Individual62 lin3e35_kap lin3e84_seq lin3e121_ind lin3e197_dash lin3e72_ind lin3e65_const lin3e112_cls lin3e72_join lin3e69_seq lin3e56_memo
 lin3e200_size lin3e201_law.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition t0 n := lp (seqL (S n)).
Lemma sizes n : 20<=t0 n /\ wide (P0K (S (S n)+2))=4*t0 n+7 /\
 PbS n (S (qE n))=front (t0 n).
Proof.
 destruct (facts n) as (_ & _ & M & Q).
 unfold t0,front,wide. rewrite lp_S in *.
 destruct (memo_seq_closed n) as (_ & H & J & _).
 pose proof (lev_pa (S n) (seqL n) ltac:(lia) H J).
 unfold aL in *. lia.
Qed.
End lin3e201_apply.

Module lin3e202_five.
Import Individual62 lin3e201_apply lin3e96_inst.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma five_t : t0 1=3922.
Proof. exact lp2_lv5. Qed.
End lin3e202_five.

Module lin3e208_value.
Import Individual62 lin3e35_kap lin3e36_res lin3e17_any lin3e82_word lin3e136_gap lin3e17_val lin3e197_turn lin3e93_sweep lin3e204_room lin3e38_lvk
 lin3e205_fall lin3e205_four lin3e48_abse lin3e205_arrival lin3e51_sweepv lin3e208_marker lin3e116_abs lin3e91_irr.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma amplification p V : (10<=p)%nat -> p4 p <= V ->
  2000 * p4 (S p) <= 16 * absI V (dtsN p) + 16.
Proof.
 intros H A. rewrite absI_aff,dtsN_length. pose proof (absI_dts p) as D.
 replace (16^Z.of_nat p) with (4^Z.of_nat p * 4^Z.of_nat p) in D
  by (rewrite <-Z.pow_mul_l;reflexivity).
 rewrite !p4_eq in *. rewrite p4S.
 assert (B:4^Z.of_nat 10 <= 4^Z.of_nat p) by (apply Z.pow_le_mono_r;lia).
 change (4^Z.of_nat 10) with 1048576 in B.
 revert A D B. generalize (4^Z.of_nat p) (absI 0 (dtsN p)). clear.
 intros z b A D B. pose proof (Z.mul_le_mono_nonneg_l z V z ltac:(lia) A).
 pose proof (Z.mul_le_mono_nonneg_l 1048576 z z ltac:(lia) B). lia.
Qed.
Lemma high_value ka i : (3<=ka)%nat -> (S i<=i0K ka)%nat ->
 2000*p4 (S (P0K ka)) <= arriveV ka i.
Proof.
 intros H J. destruct (start4 ka i H J) as (_ & _ & (_ & F) & _).
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (p4_Lp (P0K ka)).
 unfold arriveV. apply amplification; [lia|].
 unfold backI,PbK,left3 in F. rewrite base_scale in F.
 unfold delta. lia.
Qed.
Lemma easy_train p (I:Z) (g:N) :
 (10<=p)%nat -> 1000*p4 (S p) <= I -> I + 11 <= p4 (S (2*p+3)) ->
 32 * Z.of_nat (S p + S (2*p+3)) + 72 <= Z.of_N g ->
 vobj (K1,[0%nat],(2*p+3)%nat,I) (OT (dtsN (S (S p))) g) =
   Some (KV,[0%nat],(3 + (S p + S (2*p+3)))%nat,64 * trv (S p) (I1of (shift0 I) p) + 152 - Z.of_N g).
Proof.
 intros H A B G.
 pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as T.
 rewrite p4_eq in A.
 apply all_train; try lia.
 - rewrite p4S. lia.
 - unfold lval,I1of,shift0. cbn [hv]. rewrite (p4S (S p)).
   destruct (Nat.even (bres I)); lia.
Qed.
End lin3e208_value.

Module lin3e209_drop.
Import Individual62 lin3e35_kap lin3e205_arrival lin3e205_pair lin3e208_gaps lin3e203_ret lin3e209_supply.
Local Open Scope nat_scope.
Definition afterV ka i x y u c :=
 let p:=P0K ka in let a:=S (S i) in
 let I:=(arriveV ka a-Z.of_nat (gap4 ka a u c))%Z in
 remains (tsize p) (markV p I) (beyondDb ka i x y).
End lin3e209_drop.

Module lin3e212_upper.
Import List Arith NArith ZArith Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3e35_kap lin3e36_res lin3e17_any
 lin3b1_jump lin3e35_cst lin3e82_word lin3e107_cfold lin3e136_gap lin3e196_short lin3e17_val lin3c3_marker lin3e51_wake lin3e197_turn lin3e204_marker
 lin3e38_lvk lin3e82_tok lin3e48_abse lin3e205_arrival lin3e204_end lin3e205_pair lin3e51_sweepv lin3e208_value lin3e208_gaps lin3e203_ret
 lin3e203_train lin3e209_supply lin3e209_drop lin3e136_dv lin3e200_size lin3e93_sweep ListNotations.
Local Open Scope nat_scope.
Lemma train_cost hs : N.of_nat (tlenN hs) = (6 * N.of_nat (length hs) + lin3e48_abse.sumN hs)%N.
Proof. induction hs as [|h t IH]; [reflexivity|]. cbn [tlenN length lin3e48_abse.sumN]. lia. Qed.
Lemma train_budget p X n g : 10<=p -> length X=2*p+3 ->
 (Z.of_nat n<=65*p4 (S p))%Z -> (Z.of_nat g<=1000*p4 (S p))%Z ->
 (Z.of_nat (n+cl K1 [0%nat] X+g+(tlenN (dtsN (S (S p)))+(14+payDb p))) <= p4 (S (tsize p)))%Z.
Proof.
 intros A L B D.
 pose proof (train_cost (dtsN (S (S p)))) as T. rewrite dtsN_length in T.
 pose proof (sum_bound (S (S p))) as C. rewrite <-p4_eq,base_scale in C.
 pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as M. rewrite <-p4_eq in M.
 rewrite cl_P by (discriminate || reflexivity). cbn [hc tlen kT tc length].
 pose proof (lin3e35_cst.cellsW_le X).
 assert (F:(4096*p4 (S p)<=p4 (S (tsize p)))%Z).
 { replace (4096*p4 (S p))%Z with (p4 (S (S (S (S (S (S (S p)))))))) by (rewrite !base_scale;lia).
   rewrite !p4_eq. apply Z.pow_le_mono_r;unfold tsize;lia. }
 unfold payDb. lia.
Qed.
Theorem bounded_down q W V g n :
 2<=q -> active q W V -> (12*Z.of_nat q<=V)%Z -> (power q<=Z.of_nat g)%Z ->
 (Z.of_nat (n+cl KV [0%nat] W)<=p4 (S q))%Z ->
 forall l r, exists y, (p4 (S q)<=Z.of_nat y<=3*p4 (S q))%Z /\
 cfgK KV [0] W l n ([S0]^^g *> r) -[tm]->*
 lin3w_wipe.CHr l [2;y] [Tp] (end_train q (remains q V g) r).
Proof.
 intros H A B C T l r. destruct (covers _ _ _ _ H A C) as (M & D).
 destruct A as [L E]. pose proof (Ew_ub W) as U. rewrite L,E,<-p4_eq in U.
 assert (J:Rep (KV,[0],q,(V-Z.of_nat g)%Z) W (N.of_nat g)).
 { split;[intro F;rewrite F in L;cbn in L;lia|].
   split;[exact L|]. split; [reflexivity|]. unfold Eh;cbn [hv];lia. }
 destruct (death_V 0 q _ W _ H J ltac:(lia) ltac:(lia) D l n r) as (y & R & Y).
 rewrite Nat2N.id in R. exists y. split; [lia|exact R].
Qed.
Theorem bounded_drop ka i x y u c X n :
 3<=ka -> S (S (S i))<=i0K ka -> (0<atV ka i)%Z ->
 (4*power (tsize (P0K ka))<=Z.of_nat y)%Z ->
 (p4 (S (S (PbK ka)))<=Z.of_nat u<=60*p4 (S (P0K ka)))%Z ->
 c<=4 -> length X=2*P0K ka+3 -> Ew X=arriveV ka (S (S i)) ->
 (Z.of_nat n<=65*p4 (S (P0K ka)))%Z ->
 forall l r, exists v, (p4 (S (tsize (P0K ka)))<=Z.of_nat v<=3*p4 (S (tsize (P0K ka))))%Z /\
 arrival4 ka (S (S i)) u c X n l (restE (S (PbK ka)) (endI ka i x y) r) -[tm]->*
 lin3w_wipe.CHr l [2;v] [Tp]
  (end_train (tsize (P0K ka)) (afterV ka i x y u c) (mk6 *> r)).
Proof.
 intros H J V Y U C L E N0 l r.
 pose proof (before_train ka _ u c H J C U) as B.
 pose proof (supply ka i x y H V Y) as D.
 pose proof (high_value ka _ H J) as A.
 pose proof (Ew_ub X) as Q. rewrite L,E,<-p4_eq in Q.
 pose proof (PZ ka H). pose proof (lZ ka H).
 set (a:=S (S i)) in *. set (p:=P0K ka) in *.
 set (g:=gap4 ka a u c) in *.
 set (I:=(arriveV ka a-Z.of_nat g)%Z).
 set (b:=payDb p) in *. set (h:=beyondDb ka i x y) in *.
 pose proof (easy_train p I (N.of_nat b) ltac:(lia)
   ltac:(unfold I;lia) ltac:(unfold I;lia) ltac:(unfold b,payDb;lia)) as T.
 assert (M: Rep (K1,[0],2*p+3,I) X (N.of_nat g)).
 { split; [intro R;subst X;cbn in L;lia|]. split;[exact L|]. split;[reflexivity|].
   unfold I,Eh. cbn [hv]. lia. }
 destruct (vobjXC_ok _ (OT (dtsN (S (S p))) (N.of_nat b)) _ T _ _ M l n ([S0]^^(h-b) *> mk6 *> r)) as (W & G & j & P & R & Count).
 rewrite nat_N_Z in P,R.
 change (Rep (KV,[0],tsize p,(markV p I-Z.of_nat b)%Z) W G) in P.
 destruct P as (_ & Len & _ & Val). unfold Eh in Val. cbn [hv] in Val.
 pose proof (grown p I ltac:(lia) ltac:(unfold I;lia)) as Z. fold b in Z.
 pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (tsize p+3)) ltac:(clear;lia) ltac:(clear - p;lia)) as Pos. fold (power (tsize p)) in Pos.
 pose proof (train_budget p X n g ltac:(lia) L N0 (proj2 B)) as Bound.
 cbn [clS olen1] in Count. rewrite !Nat2N.id in Count.
 destruct (bounded_down (tsize p) W (Ew W) (N.to_nat G+(h-b)) j ltac:(unfold tsize;lia)
   (conj Len eq_refl) ltac:(lia) ltac:(lia) ltac:(unfold b in Count; lia) l (mk6 *> r)) as (v & F & S1).
 exists v. split;[exact F|].
 unfold afterV. cbv zeta. fold p a g I h.
 unfold remains in S1 |- *.
 replace (markV p I - Z.of_nat h)%Z with (Ew W-Z.of_nat (N.to_nat G+(h-b)))%Z by lia.
 cbn [objsV] in R. rewrite !Nat2N.id,dts_dtsN in R.
 change (dts (S (S p))) with (6*Lp (PbK ka)::dts (PbK ka)) in R.
 unfold arrival4,restE. replace (S (PbK ka)-1) with (PbK ka) by lia.
 unfold h,beyondDb in R. fold (beyondDb ka i x y) in R |- *. fold h.
 rewrite zsplit in S1.
 eapply evstep_trans;[|exact S1].
 replace h with (b+(h-b)) at 1 by lia. rewrite zsplit. exact R.
Qed.
End lin3e212_upper.

Module lin3e216_room.
Import List Arith NArith ZArith Lia Individual62 ES_v3 lin3r_rules lin3t_round lin3e17_any lin3b1_jump lin3e35_cst lin3e82_word lin3e107_cfold
 lin3e136_gap lin3e17_val lin3e190_merge lin3e38_lvk lin3e212_upper lin3e197_turn lin3e197_bounds lin3e197_dash lin3e200_size lin3e201_law
 lin3e51_wakef lin3e203_parent lin3e93_sweep ListNotations.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition frozenLen t := length (fzBL (front t) 0)+1+needed t.
Lemma frozen_bound t : 20<=t ->
 (Z.of_nat (frozenLen t)<=8*p4 (front t))%Z.
Proof.
 intro H. destruct (layout _ H) as (_ & Y & _ & E & F).
 unfold frozenLen,fzBL. rewrite !length_app,flat_len,E,!lpow_length.
 cbn [rl rtl length] in F |- *.
 pose proof (p4_Lp (front t-1)) as L.
 replace (S (front t-1)) with (front t) in L by (unfold front;lia).
 pose proof (lin3e38_lvk.p4_lin (front t) ltac:(unfold front;lia)) as R.
 rewrite <-p4_eq in R. assert (20<=front t) by (unfold front;lia). lia.
Qed.
Lemma compare_p4 p q : p<=q -> (p4 p<=p4 q)%Z.
Proof. intros. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
Lemma span_limit p G : 5<=p -> permit p G ->
 (Z.of_nat (span p G)<=16*p4 (S p))%Z.
Proof.
 intros HP H. destruct (shrink_info _ _ H) as (_ & _ & S1).
 pose proof H as (P & _).
 destruct (W0_facts p ltac:(lia)) as (_ & L & _).
 pose proof (Ew_ub (W0 p)) as E. rewrite L,<-p4_eq in E.
 pose proof (lin3e35_cst.cellsW_le (W0 p)) as C. rewrite L in C.
 pose proof (lin3e38_lvk.p4_lin (S p) ltac:(lia)) as R. rewrite <-p4_eq in R.
 pose proof (train_cost (dtsN (p-1))) as T. rewrite dtsN_length in T.
 pose proof (sum_bound (p-1)) as U.
 pose proof (compare_p4 (p-1) (S p) ltac:(lia)) as A. rewrite p4_eq in A at 1.
 unfold span. rewrite <-dts_dtsN,trainL_len,cl_P by (discriminate || reflexivity).
 cbn [hc tlen kT tc length]. rewrite L. lia.
Qed.
Lemma full_limit t p G gd W n :
 20<=t -> wide p=4*t+7 -> permit p G -> out_spec p G W n ->
 (Z.of_nat gd<=afterE p G)%Z ->
 (Z.of_nat (span p G+gd+frozenLen t)<=p4 (S (sizeV t)))%Z.
Proof.
 intros H M A (L & E & _) D.
 pose proof (span_limit p G ltac:(unfold wide in M;lia) A).
 pose proof (Ew_ub W) as X. rewrite L,E,<-p4_eq in X.
 pose proof (frozen_bound t H).
 pose proof (compare_p4 (front t) (S (wide p)) ltac:(unfold front;lia)).
 pose proof (compare_p4 (S p) (S (wide p)) ltac:(unfold wide;lia)).
 pose proof (compare_p4 (S (S (S (S (wide p))))) (S (sizeV t)) ltac:(unfold sizeV;lia)) as J.
 rewrite !base_scale in J. lia.
Qed.
Lemma frozen_mass t g X m W n :
 (forall l r,
 cfgR l m (regP [0] X) (tc t1 *> [S0]^^2 *> fzB (front t) ([S1] *> [S0]^^(needed t+g) *> r)) -[tm]->*
 cfgK KV [0] W l n ([S0]^^g *> r)) ->
 n+cl KV [0] W=full K1 [0] X m 2+frozenLen t.
Proof.
 intro R.
 pose proof (conserve_K K1 [0] X m
   ([S0]^^2 ++ fzBL (front t) 0 ++ [S1] ++ [S0]^^(needed t+g))
   KV [0] W n ([S0]^^g)) as T.
 assert (P:n+cl KV [0] W+length ([S0]^^g)=
 m+cl K1 [0] X+length ([S0]^^2 ++ fzBL (front t) 0 ++ [S1] ++ [S0]^^(needed t+g))).
 { apply T. intros l r. rewrite !Str_app_assoc,<-fzB_L. apply R. }
 rewrite !length_app,!lpow_length in P. unfold full,frozenLen. cbn [length] in P. lia.
Qed.
End lin3e216_room.

Module lin3e221_cross.
Import lin3r_rules lin3r_round lin3b1_jump lin3e35_kap lin3e212_merge lin3e212_short lin3e36_resK lin3e115_entry lin3e92_crossz lin3e83_law lin3s3_ret
 lin3e92_inv lin3e92_climb lin3e20_asc lin3e9_unit lin3e9_inv lin3e220_front lin3e221_blocks.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem cross_all ka nn b t l r (G:N) :
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t -> (4096<=G)%N ->
 let P:=PK ka in let i:=i6K ka b in let z:=remT ka i (2+t) in
 let s:=exS P (Z.to_N z) in let n:=exN P (Z.to_N z) in
 (0<=z)%Z /\ (s<=2*LpN (S P))%N /\ (3*Z.of_N s+Z.of_N n=KR P-3*z)%Z /\
 Z.of_N (bOf (S P) s)=(KR P-4*z)%Z /\
 walkS (two_more ka b l) (blocks ka (i4K ka b) t) (G+2) r -[tm]->+
 Arr l (blocks ka i t) P s n (G-4) r.
Proof.
 intros K F J A M HG P i z s n. fold i in M.
 destruct (enable_down _ _ _ 2 K M ltac:(lia)) as (V & C).
 destruct (first_gap ka nn b K F J V C) as (g & H & D). fold i in D.
 set (X:=Z.to_N (tok1 ka (i4K ka b))).
 set (Xs:=map Z.to_N (map (tokJ ka (i4K ka b)) (seq 2 t))).
 destruct (decode_blocks _ _ _ K A) as (L & EX & EY).
 fold X Xs in L,EX,EY.
 set (k:=N.to_nat G).
 destruct (climb_tokJ_reg ka nn b l [] (repeat Tp (S k)) r X Xs t g (remT ka i 2)
    K F J (Forall_nil _) eq_refl L EX EY ltac:(rewrite EX;exact H) D
    ltac:(intro Z0;exact (enable_down ka i t (t+1) K M ltac:(lia))))
   as (_ & Bs & sf & nf & Ge & Y & S1 & U & Run).
 fold (i6K ka b) in Y,U,Run. fold i in Y,U,Run.
 fold P in U,Run,S1.
 pose proof (generated_blocks ka i t Bs _ Y) as B.
 destruct M as (W & C3).
 pose proof (tok_div3 ka K i (2+t) ltac:(lia) ltac:(unfold expOK,valOK in *;lia)) as T.
 fold z P in T.
 destruct (land_reg ka K i (2+t) ltac:(lia) W C3 z ltac:(fold P;lia)) as (T0 & Land).
 assert (N1:(Ge-bOf (S P) sf)%N=Z.to_N z) by (clear - U T T0;lia).
 rewrite <-N1 in Land.
 assert (HP:1<=P) by (unfold P,PK;lia).
 destruct (e9_unit P HP sf nf Ge G (ls l (btoks Bs)) r S1
    ltac:(clear - U T T0;lia) Land HG) as (S2 & _ & D2 & Q & Run2).
 rewrite N1 in S2,D2,Q,Run2. rewrite Z2N.id in D2,Q by (clear - T0;lia).
 fold s n in S2,D2,Q,Run2. rewrite <- (KR_KU _ HP) in D2.
 split;[exact T0|]. split;[exact S2|]. split;[clear - D2;lia|]. split;[exact Q|].
 assert (Eq:N.to_nat (G+2)=S (S k)) by (clear - k;unfold k;lia).
 rewrite (walkS_chr _ _ _ _ k Eq).
 eapply progress_evstep_trans;[exact Run|].
 rewrite <- (lin3d40_hp.rs_rep (N.to_nat G) r) in Run2.
 unfold Arr. rewrite <-B. cbn [btoks flat_map]. rewrite ls_app3.
 replace (N.to_nat (6+3*sf+nf)) with (6+3*N.to_nat sf+N.to_nat nf)
    by (clear;lia). exact Run2.
Qed.
End lin3e221_cross.

Module lin3e227_hidden.
Import lin3r_rules lin3r_round lin3b1_jump lin3w_episodes lin3e35_kap lin3e212_short lin3e36_resK lin3e115_entry lin3e92_crossz lin3e83_law lin3s3_ret
 lin3e92_inv lin3e92_climb lin3e20_asc lin3e9_unit lin3e9_inv lin3e220_front lin3e221_blocks.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem cross_hidden ka nn b t l r (G:N) Ke W0 r0 :
 Forall (le 2) Ke -> lin3w_wipe.startsPO' W0 = true ->
 rs (tl0 (lin3w_episodes.fw Ke W0)) r0 = [S0]^^(N.to_nat G) *> r ->
 3<=ka -> fitsK ka nn -> b+4<=nn ->
 token_floor ka (i4K ka b) t -> enables ka (i6K ka b) t -> (4096<=G)%N ->
 let P:=PK ka in let i:=i6K ka b in let z:=remT ka i (2+t) in
 let s:=exS P (Z.to_N z) in let n:=exN P (Z.to_N z) in
 (0<=z)%Z /\ (s<=2*LpN (S P))%N /\ (3*Z.of_N s+Z.of_N n=KR P-3*z)%Z /\
 Z.of_N (bOf (S P) s)=(KR P-4*z)%Z /\
 lin3w_wipe.CHr (two_more ka b l) (Ke ++ btoks (blocks ka (i4K ka b) t)) W0 r0 -[tm]->+
 Arr l (blocks ka i t) P s n (G-4) r.
Proof.
 intros HK HW R K F J A M HG P i z s n. fold i in M.
 destruct (enable_down _ _ _ 2 K M ltac:(lia)) as (V & C).
 destruct (first_gap ka nn b K F J V C) as (g & H & D). fold i in D.
 set (X:=Z.to_N (tok1 ka (i4K ka b))).
 set (Xs:=map Z.to_N (map (tokJ ka (i4K ka b)) (seq 2 t))).
 destruct (decode_blocks _ _ _ K A) as (L & EX & EY).
 fold X Xs in L,EX,EY.
 destruct (climb_tokJ_reg ka nn b l Ke W0 r0 X Xs t g (remT ka i 2)
    K F J HK HW L EX EY ltac:(rewrite EX;exact H) D
    ltac:(intro Z0;exact (enable_down ka i t (t+1) K M ltac:(lia))))
   as (_ & Bs & sf & nf & Ge & Y & S1 & U & Run).
 fold (i6K ka b) in Y,U,Run. fold i in Y,U,Run.
 fold P in U,Run,S1.
 pose proof (generated_blocks ka i t Bs _ Y) as B.
 destruct M as (W & C3).
 pose proof (tok_div3 ka K i (2+t) ltac:(lia) ltac:(unfold expOK,valOK in *;lia)) as T.
 fold z P in T.
 destruct (land_reg ka K i (2+t) ltac:(lia) W C3 z ltac:(fold P;lia)) as (T0 & Land).
 assert (N1:(Ge-bOf (S P) sf)%N=Z.to_N z) by (clear - U T T0;lia).
 rewrite <-N1 in Land.
 assert (HP:1<=P) by (unfold P,PK;lia).
 destruct (e9_unit P HP sf nf Ge G (ls l (btoks Bs)) r S1
    ltac:(clear - U T T0;lia) Land HG) as (S2 & _ & D2 & Q & Run2).
 rewrite N1 in S2,D2,Q,Run2. rewrite Z2N.id in D2,Q by (clear - T0;lia).
 fold s n in S2,D2,Q,Run2. rewrite <- (KR_KU _ HP) in D2.
 split;[exact T0|]. split;[exact S2|]. split;[clear - D2;lia|]. split;[exact Q|].
 rewrite R in Run.
 eapply progress_evstep_trans;[exact Run|].
 unfold Arr. rewrite <-B. cbn [btoks flat_map]. rewrite ls_app3.
 replace (N.to_nat (6+3*sf+nf)) with (6+3*N.to_nat sf+N.to_nat nf)
    by (clear;lia). exact Run2.
Qed.
End lin3e227_hidden.

Module lin3f40_gap.
Import Znumtheory Zpow_facts lin3e17_val lin3e72_ind lin3e84_seq lin3e96_ind lin3e112_cls lin3e112_join lin3e91_irr lin3e121_ind lin3e51_wakef.
Local Open Scope nat_scope.
Definition DeathGap (m:nat) (Fb1:N) (g:nat) (rr:side) (dst:Q*tape) : Prop :=
 exists gd:nat,
 Z.of_nat gd=gDeath (S (S m)) (seqL (S m)) (Fb0of m (aEBN m Fb1)) (dtsN (S (qE m))) /\
 dst=DthAt (S m) (Z.to_N (Fb1I (S (S m)) (seqL (S m)) (Fb0of m (aEBN m Fb1)) (dtsN (S (qE m))))) true gd
   (lin3e51_wakef.fzB (PbS m (S (qE m))) ([S1] *> [S0]^^g *> rr)).
Lemma next_front m : PbS m (S (qE m))=lin3e201_law.front (lin3e201_apply.t0 m).
Proof. unfold lin3e201_law.front,lin3e201_apply.t0. rewrite !lin3e84_seq.lp_S. lia. Qed.
End lin3f40_gap.

Module lin3e326_tokens.
Import lin3b2_rle lin3e221_blocks lin3e212_merge lin3e26_step lin3e35_kap lin3e36_res lin3e36_resK lin3e33_trunc lin3e94_trunc lin3e92_inv
 lin3e92_crossz lin3e83_law lin3e89_climb lin3e108_l1s.
Local Open Scope Z_scope.
Lemma closed_blocks ka i n : (3<=ka)%nat -> (1<=n)%nat ->
 valOKh ka i (n+1) -> capK ka<=tokJ ka i (n+1) ->
 blocks ka i n=rev (Z.to_N (tok1 ka i)::map (fB (P0K ka)) (rzC ka i n)).
Proof.
 intros K N V T. unfold blocks,values. cbn [map]. f_equal. f_equal.
 rewrite <- (blocks_closed ka K i n N V T),map_map.
 rewrite <- (map_id (map (fB (P0K ka)) (rzC ka i n))) at 2. apply map_ext. intro x. apply N2Z.id.
Qed.
Theorem truncated_walk ka nn a n Gx R l :
 (3<=ka)%nat -> fitsK ka nn -> (4<=a<=nn)%nat -> (1<=n)%nat ->
 let i:=(i0K ka+(a-2))%nat in
 valOKh ka i (n+1) -> capK ka<=tokJ ka i (n+1) ->
 TrL ka a n Gx [] R l (walkS l (blocks ka i n) (Gx+2)%N (den R 0inf)).
Proof.
 intros K F Ha Hn i Hv Hc. rewrite closed_blocks by assumption.
 destruct (arr_vals ka nn (a-2) K F ltac:(lia)) as (sf & nf & _ & _ & _ & _ & Et). fold i in Et.
 unfold TrL,TrS,InvS. cbn [runsT runsL]. fold i.
 exists (Z.to_N (tok1 ka i)). split.
 { exists (@nil N),(Gx+2)%N,R. split;[constructor|]. split;[lia|]. split;[reflexivity|].
   replace (Gx+2-2)%N with Gx by lia. reflexivity. }
 split;[lia|]. split;[destruct n;[lia|discriminate]|].
 split;[exact (trG_closed ka K i n Hn Hv Hc)|]. split.
 - unfold rzC. destruct n;[lia|]. cbn [seq map hd].
   pose proof (tok_div3 ka K i 2 (le_n 2) ltac:(unfold valOKh,expOK in *;lia)) as E.
   pose proof (R30_tok ka nn K F (a-4) ltac:(lia)) as U.
   replace (i0K ka+(a-4+2))%nat with i in U by (unfold i;lia). rewrite U. lia.
 - pose proof (L30_tok ka nn K F (a-2) ltac:(lia)) as U.
   fold i in U. rewrite U. rewrite Z2N.id by lia. reflexivity.
Qed.
End lin3e326_tokens.

Module lin3zq_form.
(* The row state TrL on a tape with marks of earlier rows before the row (Bs2): the gaps there become the front of the remainder R. *)
Import Individual62 ES_v3 lin3r_rules lin3b2_rle lin3s11_tape lin3e9_inv lin3e9_ret lin3e20_asc lin3e221_blocks lin3e212_merge lin3e26_step
 lin3e35_kap lin3e36_res lin3e36_resK lin3e33_trunc lin3e94_trunc lin3e92_inv lin3e92_crossz lin3e83_law lin3e89_climb lin3e108_l1s lin3e326_tokens
 List Arith NArith ZArith Bool Lia ListNotations.
Local Open Scope Z_scope.
Theorem row_form ka nn a n Gx R l Bs2 aw Rr :
 (3<=ka)%nat -> fitsK ka nn -> (4<=a<=nn)%nat -> (1<=n)%nat ->
 let i:=(i0K ka+(a-2))%nat in
 valOKh ka i (n+1) -> capK ka<=tokJ ka i (n+1) ->
 ge2 Bs2 -> (2<=aw)%N -> gapsR Bs2 ([S0]^^(N.to_nat (aw-2)) *> den Rr 0inf)=[S0]^^(N.to_nat Gx) *> den R 0inf ->
 TrL ka a n Gx [] R l (Walk l (Bs2++blocks ka i n) aw Rr).
Proof.
 intros K F Ha Hn i Hv Hc G2 A2 Gp. rewrite closed_blocks by assumption.
 destruct (arr_vals ka nn (a-2) K F ltac:(lia)) as (sf & nf & _ & _ & _ & _ & Et). fold i in Et.
 unfold TrL,TrS,InvS. cbn [runsT runsL]. fold i.
 exists (Z.to_N (tok1 ka i)). split.
 { exists Bs2,aw,Rr. split;[exact G2|]. split;[exact A2|]. split;[reflexivity|exact Gp]. }
 split;[lia|]. split;[destruct n;[lia|discriminate]|].
 split;[exact (trG_closed ka K i n Hn Hv Hc)|]. split.
 - unfold rzC. destruct n;[lia|]. cbn [seq map hd].
   pose proof (tok_div3 ka K i 2 (le_n 2) ltac:(unfold valOKh,expOK in *;lia)) as E.
   pose proof (R30_tok ka nn K F (a-4) ltac:(lia)) as U.
   replace (i0K ka+(a-4+2))%nat with i in U by (unfold i;lia). rewrite U. lia.
 - pose proof (L30_tok ka nn K F (a-2) ltac:(lia)) as U.
   fold i in U. rewrite U. rewrite Z2N.id by lia. reflexivity.
Qed.
(* the marks Bs2 and the gap g after them, turned into the first gap and the items after it *)
Fixpoint opens (Bs2 : list N) (g : N) (Z : list titem) : N * list titem :=
 match Bs2 with [] => (g,Z) | X::t => opens t (X-2)%N (TRun (S1,6%N)::TRun (S0,g)::Z) end.
Lemma opens_ok Bs2 : forall g Z g' Z', opens Bs2 g Z=(g',Z') ->
 gapsR Bs2 ([S0]^^(N.to_nat g) *> den (matI Z) 0inf)=[S0]^^(N.to_nat g') *> den (matI Z') 0inf.
Proof.
 induction Bs2 as [|X t IH];intros g Z g' Z' H;[injection H as <- <-;reflexivity|].
 cbn [opens gapsR] in *. rewrite <-(IH _ _ _ _ H). reflexivity.
Qed.
End lin3zq_form.
