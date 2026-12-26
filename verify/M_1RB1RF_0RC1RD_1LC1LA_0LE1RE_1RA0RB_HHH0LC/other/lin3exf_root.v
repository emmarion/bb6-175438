From L3 Require lin3e27_geo lin3e697_power lin3e83_law lin3ex7_c_w48_fast lin3ex7_exact lin3ex7_pow lin3ex7_tests lin3exd_stop lin3i04_start lin3i20_start lin3w08_pow lin3w13_rootg lin3y03_num.
From Coq Require Import Arith NArith ZArith Lia.
Local Open Scope Z_scope.
Notation pK := lin3e83_law.pK.
Notation Yq := lin3e83_law.Yq.
Notation lam2 := lin3e27_geo.lam2.
Notation mu := (lin3e27_geo.muL lin3e27_geo.lam2).
Notation paired := lin3e697_power.paired.
Notation N1 := lin3i04_start.N1.
Notation N2 := lin3i04_start.N2.
Notation cL20 := lin3i20_start.cL20.
Notation rootKind := lin3y03_num.rootKind.
Notation Lc := (lin3i20_start.cL20*4096).
Definition mid (ev:bool) : Z := if ev then 1 else lam2.
Definition top (ev:bool) : Z := if ev then 1 else mu.
Definition under (Lv f A X:Z) : Prop := (1000*Lv+1)*N1*X<=f*N2*A.
Definition above (Lv c m A X:Z) : Prop := c*A<=m*Lv*Lc*X.
Definition dateC (ev:bool) (A X:Z) : Prop := (if ev then X*N1<=lam2*N2*A else X*N1<=N2*A) /\ above (top ev) (lam2*2^30+1) 1 A X.
Definition ccell (ev:bool) (r:rootKind) (A X:Z) : Prop := match r with
 | lin3y03_num.First => above (mid ev) (lam2*2^37) 3 A X
 | lin3y03_num.FirstOdd => ev=false /\ above (mid ev) (lam2*2^35) 1 A X
 | lin3y03_num.Extra => under (mid ev) 31999 A X /\ above (top ev) (lam2*2^37) 3 A X
 | lin3y03_num.Void => ev=true /\ under (mid ev) 31999 A X
 | lin3y03_num.Low => ev=false /\ under (top ev) 7466 A X
 | lin3y03_num.Mid => under (top ev) 7999 A X /\ above (top ev) (281*lam2*2^32) 150 A X
 | lin3y03_num.High => under (top ev) 15999 A X /\ above (top ev) (301*lam2*2^32) 150 A X end.
Definition rcell (ev:bool) (r:rootKind) (A X:Z) : Prop := dateC ev A X /\ ccell ev r A X.
Definition rwin (ev:bool) (A X:Z) : Prop := if ev then X*N1<=lam2*N2*A /\ N2*A<X*N1 else X*N1<=N2*A /\ N2*A<mu*X*N1.
Definition rgap (ev:bool) (A X:Z) : Prop := if ev then
    (3*Lc*X<lam2*2^37*A /\ 31999*N2*A<1001*N1*X)
 \/ (Lc*X<(lam2*2^30+1)*A /\ N2*A<X*N1)
 else
    (Lc*X<2^35*A /\ 31999*N2*A<(1000*lam2+1)*N1*X)
 \/ (3*mu*Lc*X<lam2*2^37*A /\ 15999*N2*A<(1000*mu+1)*N1*X)
 \/ (150*mu*Lc*X<301*lam2*2^32*A /\ 7999*N2*A<(1000*mu+1)*N1*X)
 \/ (150*mu*Lc*X<281*lam2*2^32*A /\ 7466*N2*A<(1000*mu+1)*N1*X)
 \/ (mu*Lc*X<(lam2*2^30+1)*A /\ N2*A<mu*X*N1).
Lemma n1_val : N1=3590004782356843500355785734662321680034230697984. Proof. vm_compute. reflexivity. Qed.
Lemma n2_val : N2=307673983997509946572800000. Proof. vm_compute. reflexivity. Qed.
Lemma lc_val : Lc=lin3i20_start.cL20*4096. Proof. reflexivity. Qed.
Lemma cl_val : cL20=208964500629416269667739723117510000000. Proof. vm_compute. reflexivity. Qed.
Lemma lam_val : lam2=68317413376. Proof. reflexivity. Qed.
Lemma mu_val : mu=273269653501. Proof. reflexivity. Qed.
Ltac nums := rewrite ?n1_val,?n2_val,?cl_val,?mu_val,?lam_val in *.
Lemma cell_win ev r A X : 0<A -> 0<X -> rcell ev r A X -> rwin ev A X.
Proof. intros PA PX ((D1 & D2) & _). unfold above,top in D2. unfold rwin. destruct ev;nums;lia. Qed.
Theorem split_disjoint ev r A X : 0<A -> 0<X -> rgap ev A X -> ~rcell ev r A X.
Proof.
 intros PA PX G ((D1 & D2) & H). unfold rgap in G. unfold above,top in D2.
 destruct ev,r;cbn [ccell] in H;unfold under,above,mid,top in H;nums;lia.
Qed.
Theorem split_cover ev A X : 0<A -> 0<X -> rwin ev A X -> (exists r,rcell ev r A X) \/ rgap ev A X.
Proof.
 intros PA PX W. unfold rgap,rcell,dateC,rwin in *. unfold above,under,top,mid. destruct ev;cbv iota;destruct W as (W1 & W2).
 - destruct (Z_le_gt_dec ((lam2*2^30+1)*A) (1*1*Lc*X)) as [H1|H1];[|right;right;nums;lia].
   destruct (Z_le_gt_dec (lam2*2^37*A) (3*1*Lc*X)) as [H2|H2];[left;exists lin3y03_num.First;cbn [ccell];unfold above,mid;split;[split|];nums;lia|].
   destruct (Z_le_gt_dec ((1000*1+1)*N1*X) (31999*N2*A)) as [H3|H3];[|right;left;nums;lia].
   left. exists lin3y03_num.Void. cbn [ccell]. unfold under,mid. split;[split|split;[reflexivity|]];nums;lia.
 - destruct (Z_le_gt_dec ((lam2*2^30+1)*A) (1*mu*Lc*X)) as [H1|H1];[|right;do 4 right;nums;lia].
   destruct (Z_le_gt_dec (lam2*2^35*A) (1*lam2*Lc*X)) as [H2|H2];[left;exists lin3y03_num.FirstOdd;cbn [ccell];unfold above,mid;split;[split|split;[reflexivity|]];nums;lia|].
   destruct (Z_le_gt_dec ((1000*lam2+1)*N1*X) (31999*N2*A)) as [H3|H3];[|right;left;nums;lia].
   destruct (Z_le_gt_dec (lam2*2^37*A) (3*mu*Lc*X)) as [H4|H4];[left;exists lin3y03_num.Extra;cbn [ccell];unfold above,under,mid,top;split;[split|split];nums;lia|].
   destruct (Z_le_gt_dec ((1000*mu+1)*N1*X) (15999*N2*A)) as [H5|H5];[|right;right;left;nums;lia].
   destruct (Z_le_gt_dec (301*lam2*2^32*A) (150*mu*Lc*X)) as [H6|H6];[left;exists lin3y03_num.High;cbn [ccell];unfold above,under,top;split;[split|split];nums;lia|].
   destruct (Z_le_gt_dec ((1000*mu+1)*N1*X) (7999*N2*A)) as [H7|H7];[|right;do 2 right;left;nums;lia].
   destruct (Z_le_gt_dec (281*lam2*2^32*A) (150*mu*Lc*X)) as [H8|H8];[left;exists lin3y03_num.Mid;cbn [ccell];unfold above,under,top;split;[split|split];nums;lia|].
   destruct (Z_le_gt_dec ((1000*mu+1)*N1*X) (7466*N2*A)) as [H9|H9];[|right;do 3 right;left;nums;lia].
   left. exists lin3y03_num.Low. cbn [ccell]. unfold under,top. split;[split|split;[reflexivity|]];nums;lia.
Qed.
Definition XR (k:nat) (a:Z) : Z := paired^a*Yq k 20 5.
Lemma paired_val : paired=lam2*mu. Proof. reflexivity. Qed.
Lemma xr_pos k a : (7<=k)%nat -> 0<=a -> 0<XR k a.
Proof. intros K A. unfold XR. pose proof (lin3w13_rootg.yq_pos k K). apply Z.mul_pos_pos;[apply Z.pow_pos_nonneg;[reflexivity|exact A]|lia]. Qed.
Lemma xr_succ k a : 0<=a -> XR k (a+1)=paired*XR k a.
Proof. intro A. unfold XR. rewrite Z.pow_add_r by lia. ring. Qed.
Lemma xr_mono k a b : (7<=k)%nat -> 0<=a -> a<b -> paired*XR k a<=XR k b.
Proof.
 intros K A L. replace b with (a+1+(b-a-1)) by ring. unfold XR. rewrite !Z.pow_add_r by lia. pose proof (lin3w13_rootg.yq_pos k K).
 assert (1<=paired^(b-a-1)) by (pose proof (Z.pow_pos_nonneg paired (b-a-1) eq_refl ltac:(lia));lia). assert (0<paired^a) by (apply Z.pow_pos_nonneg;[reflexivity|lia]).
 rewrite Z.pow_1_r. replace (paired^a*paired*paired^(b-a-1)*Yq k 20 5) with ((paired*(paired^a*Yq k 20 5))*paired^(b-a-1)) by ring.
 assert (0<paired*(paired^a*Yq k 20 5)) by (apply Z.mul_pos_pos;[reflexivity|nia]). nia.
Qed.
Lemma win_period ev A X : rwin ev A X -> X*N1<=lam2*N2*A /\ N2*A<mu*X*N1.
Proof. unfold rwin. destruct ev;intros (H1 & H2);nums;split;nia. Qed.
Theorem rwin_unique k a b ev ev' : (7<=k)%nat -> 0<=a -> 0<=b -> 0<2^pK k -> rwin ev (2^pK k) (XR k a) -> rwin ev' (2^pK k) (XR k b) -> a=b /\ ev=ev'.
Proof.
 intros K A B PA W W'. assert (E:a=b).
 { apply win_period in W. apply win_period in W'. pose proof (xr_pos k a K A). pose proof (xr_pos k b K B).
   destruct (Z.lt_trichotomy a b) as [L|[L|L]];[exfalso|exact L|exfalso].
   - pose proof (xr_mono k a b K A L) as M. rewrite paired_val in M. nums. nia.
   - pose proof (xr_mono k b a K B L) as M. rewrite paired_val in M. nums. nia. }
 subst b. split;[reflexivity|]. unfold rwin in W,W'. destruct ev,ev';[reflexivity|exfalso;lia|exfalso;lia|reflexivity].
Qed.
Lemma low_root k : (7<=k)%nat -> mu*XR k 1*N1<=N2*2^pK k.
Proof.
 intro K. unfold XR. rewrite Z.pow_1_r. rewrite lin3exd_stop.Yq_closed. set (u:=4^Z.of_nat k).
 assert (U:u=2^(2*Z.of_nat k)) by (unfold u;rewrite Z.pow_mul_r by lia;reflexivity).
 assert (U7:2^14<=u) by (rewrite U;apply Z.pow_le_mono_r;lia).
 assert (C:87+30*u<=2^5*u) by lia.
 set (c0:=mu*paired*(2^50*(1479*1021^3))*N1).
 assert (Kc:c0<2^380) by (unfold c0;vm_compute;reflexivity). assert (Cp:0<c0) by (unfold c0;vm_compute;reflexivity).
 replace (mu*(paired*(2^50*(1479*1021^3*(87+30*u))))*N1) with (c0*(87+30*u)) by (unfold c0;ring).
 assert (N2p:1<=N2) by (vm_compute;discriminate).
 apply Z.le_trans with (2^380*(2^5*u));[apply Z.mul_le_mono_nonneg;lia|].
 pose proof (lin3exd_stop.pK_lin k K). rewrite U,<-!Z.pow_add_r by lia.
 assert (0<2^pK k) by (apply Z.pow_pos_nonneg;lia).
 apply Z.le_trans with (2^pK k);[apply Z.pow_le_mono_r;lia|]. nia.
Qed.
Lemma find_least (f:nat->Z) B n : B<f n -> exists m,B<f m /\ (m=O \/ f (pred m)<=B).
Proof.
 induction n as [|n IH];intro H;[exists O;split;[exact H|left;reflexivity]|].
 destruct (Z_lt_ge_dec B (f n)) as [L|L];[exact (IH L)|]. exists (S n). split;[exact H|right;cbn [pred];lia].
Qed.
Theorem rwin_exists k : (7<=k)%nat -> exists a ev,2<=a /\ rwin ev (2^pK k) (XR k a).
Proof.
 intro K. set (A:=2^pK k). assert (P0:0<=pK k) by (pose proof (lin3exd_stop.pK_lin k K);lia).
 set (f:=fun n:nat=>mu*XR k (Z.of_nat n)*N1).
 assert (Up:N2*A<f (Z.to_nat (pK k))).
 { unfold f,A,XR. rewrite Z2Nat.id by lia. pose proof (lin3w13_rootg.yq_pos k K) as Y.
   assert (L1:2^pK k<=paired^pK k) by (apply Z.pow_le_mono_l;vm_compute;split;discriminate).
   assert (0<2^pK k) by (apply Z.pow_pos_nonneg;lia). nums. nia. }
 destruct (find_least f (N2*A) _ Up) as (m & H1 & H2).
 assert (Lo:f 1%nat<=N2*A) by (exact (low_root k K)).
 assert (Mo:forall n,f n<=f (S n)).
 { intro n. unfold f. rewrite Nat2Z.inj_succ. rewrite <-Z.add_1_r. rewrite xr_succ by lia. pose proof (xr_pos k (Z.of_nat n) K ltac:(lia)). nums. rewrite paired_val. nums. nia. }
 assert (M2:(2<=m)%nat).
 { destruct m as [|[|m]];[pose proof (Mo O);lia|cbn [pred] in H2;destruct H2 as [H2|H2];[discriminate|];pose proof (Mo O);lia|lia]. }
 destruct H2 as [H2|H2];[lia|]. replace (pred m) with (Z.to_nat (Z.of_nat m-1)) in H2 by lia. unfold f in H1,H2. rewrite Z2Nat.id in H2 by lia.
 pose proof (xr_succ k (Z.of_nat m-1) ltac:(lia)) as S. replace (Z.of_nat m-1+1) with (Z.of_nat m) in S by ring.
 pose proof (xr_pos k (Z.of_nat m-1) K ltac:(lia)) as XP.
 exists (Z.of_nat m). destruct (Z_lt_ge_dec (N2*A) (XR k (Z.of_nat m)*N1)) as [E|E].
 - exists true. split;[lia|]. unfold rwin. split;[|exact E]. rewrite S. rewrite paired_val. nums. nia.
 - exists false. split;[lia|]. unfold rwin. split;[lia|exact H1].
Qed.
Lemma nn_lam0 : 0<=lam2. Proof. vm_compute. discriminate. Qed.
Section Sound.
Context {w:lin3ex7_pow.Width}.
From L3 Require Import lin3ex7_c_y03_num.
Variables (k:nat) (C:Z).
Hypotheses (K:(7<=k)%nat) (C4:4<=C).
Local Notation X := (XR k (C/2)).
Lemma y_nn : 0<=Yq k 20 5. Proof. pose proof (lin3w13_rootg.yq_pos k K). lia. Qed.
Lemma half2 : 2<=C/2. Proof. apply Z.div_le_lower_bound;lia. Qed.
Lemma lowY_nn : 0<=lowY k. Proof. unfold lowY. apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|exact y_nn]. Qed.
Lemma under_snd Lv f : 0<=Lv -> 0<=f -> underP k C Lv f=true -> under Lv f (2^pK k) X.
Proof.
 intros L F H. unfold underP in H. pose proof half2. pose proof y_nn.
 apply (leZ_bounds _ _ _ _ (pairU_ok (C/2) ((1000*Lv+1)*massY k) ltac:(lia) ltac:(unfold massY;apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;[lia|vm_compute;discriminate]])) (powD2_ok k (f*N2) ltac:(apply Z.mul_nonneg_nonneg;[lia|vm_compute;discriminate]))) in H.
 unfold under,XR. unfold massY in H. nia.
Qed.
Lemma above_snd Lv c m : 0<=Lv -> 0<=c -> 0<=m -> aboveP k C Lv c m=true -> above Lv c m (2^pK k) X.
Proof.
 intros L Cn M H. unfold aboveP in H. pose proof half2. pose proof y_nn.
 apply (leZ_bounds _ _ _ _ (powU2_ok k c Cn) (pairD_ok (C/2) (m*Lv*lowY k) ltac:(lia) ltac:(pose proof lowY_nn;apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|];lia))) in H.
 unfold above,XR. unfold lowY in H. nia.
Qed.
Lemma limit_snd : limitP k C=true -> if Z.even C then X*N1<=lam2*N2*2^pK k else X*N1<=N2*2^pK k.
Proof.
 intro H. unfold limitP in H. pose proof half2. pose proof y_nn. assert (Mn:0<=mu) by (vm_compute;discriminate).
 assert (Nn:0<=N2) by (vm_compute;discriminate). assert (N1n:0<=N1) by (vm_compute;discriminate).
 destruct (Z.even C).
 - apply (leZ_bounds _ _ _ _ (pairU_ok (C/2-1) (mu*massY k) ltac:(lia) ltac:(unfold massY;apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia])) (powD2_ok k N2 Nn)) in H.
   unfold XR. replace (C/2) with (C/2-1+1) by ring. rewrite Z.pow_add_r,Z.pow_1_r by lia. set (P:=paired^(C/2-1)) in *. rewrite paired_val. unfold massY in H.
   replace (P*(lam2*mu)*Yq k 20 5*N1) with (lam2*(P*(mu*(Yq k 20 5*N1)))) by ring. replace (lam2*N2*2^pK k) with (lam2*(N2*2^pK k)) by ring.
   apply Z.mul_le_mono_nonneg_l;[exact nn_lam0|exact H].
 - apply (leZ_bounds _ _ _ _ (pairU_ok (C/2) (1*massY k) ltac:(lia) ltac:(unfold massY;apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia])) (powD2_ok k N2 Nn)) in H.
   unfold XR. unfold massY in H. nia.
Qed.
End Sound.
Section Exact.
Variables (S0:Z) (S1:(S0<=?1073741808)=true).
Local Notation ex := (lin3ex7_exact.ex S0 S1).
From L3 Require Import lin3ex7_c_y03_num.
Variables (k:nat) (C:Z).
Hypotheses (K:(7<=k)%nat) (C4:4<=C).
Local Notation X := (XR k (C/2)).
Lemma under_iff Lv f : 0<=Lv -> 0<=f -> (@underP ex k C Lv f=true <-> under Lv f (2^pK k) X).
Proof.
 intros L F. split;[exact (under_snd k C K C4 Lv f L F)|]. intro H. assert (2<=C/2) by (apply Z.div_le_lower_bound;lia). assert (0<=Yq k 20 5) by (pose proof (lin3w13_rootg.yq_pos k K);lia).
 assert (Mn:0<=(1000*Lv+1)*massY k) by (unfold massY;apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;[lia|vm_compute;discriminate]]).
 assert (Fn:0<=f*N2) by (apply Z.mul_nonneg_nonneg;[lia|vm_compute;discriminate]).
 assert (H':paired^(C/2)*((1000*Lv+1)*massY k)<=f*N2*2^scaleT k) by (rewrite <-scale_ok;unfold under,XR in H;unfold massY;nia).
 unfold underP. rewrite lin3ex7_c_w48_fast.leZ_eq. refine (lin3ex7_tests.le_ex_b S0 S1 _ _ _ _ _ _ H').
 - apply lin3ex7_tests.mulU_lb;[apply lin3ex7_tests.zpU_lb;[lia|apply lin3ex7_tests.const_lb;exact pair_nn]|apply lin3ex7_tests.const_lb;exact Mn].
 - exact (lin3ex7_tests.mulD_ub S0 S1 _ _ _ _ Fn (Z.pow_nonneg 2 _ ltac:(discriminate)) (lin3ex7_tests.const_ub S0 S1 _ Fn) (lin3w08_pow.UB_two _ (scale_nn k))).
Qed.
Lemma above_iff Lv c m : 0<=Lv -> 0<=c -> 0<=m -> (@aboveP ex k C Lv c m=true <-> above Lv c m (2^pK k) X).
Proof.
 intros L Cn M. split;[exact (above_snd k C K C4 Lv c m L Cn M)|]. intro H. assert (2<=C/2) by (apply Z.div_le_lower_bound;lia). assert (0<=Yq k 20 5) by (pose proof (lin3w13_rootg.yq_pos k K);lia).
 assert (Mn:0<=m*Lv*lowY k) by (assert (0<=lowY k) by (unfold lowY;apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|lia]);apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg|];lia).
 assert (H':c*2^scaleT k<=paired^(C/2)*(m*Lv*lowY k)) by (rewrite <-scale_ok;unfold above,XR in H;unfold lowY;nia).
 unfold aboveP. rewrite lin3ex7_c_w48_fast.leZ_eq. refine (lin3ex7_tests.le_ex_b S0 S1 _ _ _ _ _ _ H').
 - exact (lin3ex7_tests.mulU_lb S0 S1 _ _ _ _ (lin3ex7_tests.const_lb S0 S1 _ Cn) (lin3w08_pow.LB_two _ (scale_nn k))).
 - apply lin3ex7_tests.mulD_ub;[exact (pn_nn _)|exact Mn| |apply lin3ex7_tests.const_ub;exact Mn].
   apply lin3ex7_tests.zpD_ub;[exact pair_nn|lia|apply lin3ex7_tests.const_ub;exact pair_nn].
Qed.
Lemma limit_iff : @limitP ex k C=true <-> (if Z.even C then X*N1<=lam2*N2*2^pK k else X*N1<=N2*2^pK k).
Proof.
 split;[exact (limit_snd k C K C4)|]. intro H. assert (2<=C/2) by (apply Z.div_le_lower_bound;lia). assert (0<=Yq k 20 5) by (pose proof (lin3w13_rootg.yq_pos k K);lia). assert (Mn:0<=mu) by (vm_compute;discriminate).
 assert (Nn:0<=N2) by (vm_compute;discriminate). assert (N1n:0<=N1) by (vm_compute;discriminate).
 unfold limitP. rewrite lin3ex7_c_w48_fast.leZ_eq. destruct (Z.even C).
 - assert (H':paired^(C/2-1)*(mu*massY k)<=N2*2^scaleT k).
   { rewrite <-scale_ok. unfold XR in H. replace (C/2) with (C/2-1+1) in H by ring. rewrite Z.pow_add_r,Z.pow_1_r in H by lia. set (P:=paired^(C/2-1)) in *. rewrite paired_val in H. unfold massY.
     apply (Z.mul_le_mono_pos_l _ _ lam2 ltac:(vm_compute;reflexivity)). replace (lam2*(P*(mu*(Yq k 20 5*N1)))) with (P*(lam2*mu)*Yq k 20 5*N1) by ring.
     replace (lam2*(N2*2^pK k)) with (lam2*N2*2^pK k) by ring. exact H. }
   assert (Mm:0<=mu*massY k) by (unfold massY;apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia]).
   refine (lin3ex7_tests.le_ex_b S0 S1 _ _ _ _ _ _ H').
   + apply lin3ex7_tests.mulU_lb;[apply lin3ex7_tests.zpU_lb;[lia|apply lin3ex7_tests.const_lb;exact pair_nn]|apply lin3ex7_tests.const_lb;exact Mm].
   + exact (lin3ex7_tests.mulD_ub S0 S1 _ _ _ _ Nn (Z.pow_nonneg 2 _ ltac:(discriminate)) (lin3ex7_tests.const_ub S0 S1 _ Nn) (lin3w08_pow.UB_two _ (scale_nn k))).
 - assert (H':paired^(C/2)*(1*massY k)<=N2*2^scaleT k) by (rewrite <-scale_ok;unfold XR in H;unfold massY;nia).
   assert (Mm:0<=1*massY k) by (unfold massY;apply Z.mul_nonneg_nonneg;[lia|apply Z.mul_nonneg_nonneg;lia]).
   refine (lin3ex7_tests.le_ex_b S0 S1 _ _ _ _ _ _ H').
   + apply lin3ex7_tests.mulU_lb;[apply lin3ex7_tests.zpU_lb;[lia|apply lin3ex7_tests.const_lb;exact pair_nn]|apply lin3ex7_tests.const_lb;exact Mm].
   + exact (lin3ex7_tests.mulD_ub S0 S1 _ _ _ _ Nn (Z.pow_nonneg 2 _ ltac:(discriminate)) (lin3ex7_tests.const_ub S0 S1 _ Nn) (lin3w08_pow.UB_two _ (scale_nn k))).
Qed.
End Exact.
Lemma both_iff (a b:bool) : (if a then b else false)=true <-> a=true /\ b=true.
Proof. destruct a;split;intuition discriminate. Qed.
Lemma scale64 k : (7<=k)%nat -> (64<=?lin3ex7_c_y03_num.scaleT k)=true.
Proof. intro K. apply Z.leb_le. rewrite <-lin3ex7_c_y03_num.scale_ok. pose proof (lin3exd_stop.pK_lin k K). lia. Qed.
Lemma nn_lam : 0<=lam2. Proof. vm_compute. discriminate. Qed.
Lemma nn_mu : 0<=mu. Proof. vm_compute. discriminate. Qed.
Theorem root_cell S0 S1 k r C : (7<=k)%nat -> 4<=C ->
 (@lin3ex7_c_y03_num.rootT (lin3ex7_exact.ex S0 S1) k r C=true <-> rcell (Z.even C) r (2^pK k) (XR k (C/2))).
Proof.
 intros K C4. unfold lin3ex7_c_y03_num.rootT. rewrite (scale64 k K),(proj2 (Z.leb_le 4 C) C4). cbv iota.
 rewrite !both_iff. rewrite (limit_iff S0 S1 k C K C4). pose proof nn_lam. pose proof nn_mu.
 destruct r;cbn [lin3ex7_c_y03_num.classT];unfold lin3ex7_c_y03_num.topL,lin3ex7_c_y03_num.midL;rewrite <-?Z.negb_even;
 unfold rcell,dateC,ccell,top,mid;destruct (Z.even C) eqn:Ev;cbn [negb];cbv iota;rewrite ?both_iff;
 repeat (first [rewrite (above_iff S0 S1 k C K C4) by (try lia;vm_compute;discriminate)|rewrite (under_iff S0 S1 k C K C4) by (try lia;vm_compute;discriminate)]);
 unfold top,mid;cbv iota;intuition discriminate.
Qed.
Definition rootGapAt (k:nat) : Prop := exists a ev,2<=a /\ rwin ev (2^pK k) (XR k a) /\ rgap ev (2^pK k) (XR k a).
Lemma even_half a (ev:bool) : 0<=a -> let C:=2*a+(if ev then 0 else 1) in C/2=a /\ Z.even C=ev.
Proof.
 intros A C. unfold C. destruct ev.
 - split;[rewrite Z.add_0_r,Z.mul_comm,Z.div_mul;lia|rewrite Z.add_0_r,Z.even_mul;reflexivity].
 - split;[rewrite Z.mul_comm,Z.div_add_l by lia;change (1/2) with 0;lia|rewrite Z.even_add,Z.even_mul;reflexivity].
Qed.
Theorem root_half S0 S1 k : (7<=k)%nat -> ((exists r C,@lin3ex7_c_y03_num.rootT (lin3ex7_exact.ex S0 S1) k r C=true) <-> ~rootGapAt k).
Proof.
 intro K. assert (PA:0<2^pK k) by (apply Z.pow_pos_nonneg;[reflexivity|pose proof (lin3exd_stop.pK_lin k K);lia]). split.
 - intros (r & C & T) (a & ev & A2 & W & G).
   assert (C4:4<=C) by (unfold lin3ex7_c_y03_num.rootT in T;rewrite (scale64 k K) in T;destruct (4<=?C) eqn:E;[apply Z.leb_le;exact E|discriminate T]).
   apply (root_cell S0 S1 k r C K C4) in T. pose proof (half2 k C K C4) as H2.
   pose proof (cell_win _ _ _ _ PA (xr_pos k (C/2) K ltac:(lia)) T) as W'.
   destruct (rwin_unique k a (C/2) ev (Z.even C) K ltac:(lia) ltac:(lia) PA W W') as (-> & ->).
   exact (split_disjoint _ r _ _ PA (xr_pos k (C/2) K ltac:(lia)) G T).
 - intro N. destruct (rwin_exists k K) as (a & ev & A2 & W).
   destruct (split_cover ev _ _ PA (xr_pos k a K ltac:(lia)) W) as [(r & Cl)|G];[|exfalso;exact (N (ex_intro _ a (ex_intro _ ev (conj A2 (conj W G)))))].
   destruct (even_half a ev ltac:(lia)) as (E1 & E2). exists r,(2*a+(if ev then 0 else 1)).
   apply (root_cell S0 S1 k r (2*a+(if ev then 0 else 1)) K ltac:(destruct ev;lia)). rewrite E1,E2. exact Cl.
Qed.
Section Up.
Variables (w:lin3ex7_pow.Width) (k:nat) (C:Z).
Hypotheses (K:(7<=k)%nat) (C4:4<=C).
Local Notation ex := (lin3ex7_exact.ex 1073741808 eq_refl).
Lemma up_under Lv f : 0<=Lv -> 0<=f -> @lin3ex7_c_y03_num.underP w k C Lv f=true -> @lin3ex7_c_y03_num.underP ex k C Lv f=true.
Proof. intros L F H. exact (proj2 (under_iff _ _ k C K C4 Lv f L F) (under_snd k C K C4 Lv f L F H)). Qed.
Lemma up_above Lv c m : 0<=Lv -> 0<=c -> 0<=m -> @lin3ex7_c_y03_num.aboveP w k C Lv c m=true -> @lin3ex7_c_y03_num.aboveP ex k C Lv c m=true.
Proof. intros L Cn M H. exact (proj2 (above_iff _ _ k C K C4 Lv c m L Cn M) (above_snd k C K C4 Lv c m L Cn M H)). Qed.
Lemma up_limit : @lin3ex7_c_y03_num.limitP w k C=true -> @lin3ex7_c_y03_num.limitP ex k C=true.
Proof. intro H. exact (proj2 (limit_iff _ _ k C K C4) (limit_snd k C K C4 H)). Qed.
Ltac nnz := first [apply lin3ex7_c_y03_num.top_nn|apply lin3ex7_c_y03_num.mid_nn|lia|(vm_compute;discriminate)].
Lemma up_root r : @lin3ex7_c_y03_num.rootT w k r C=true -> @lin3ex7_c_y03_num.rootT ex k r C=true.
Proof.
 intro T. unfold lin3ex7_c_y03_num.rootT in *. rewrite (scale64 k K),(proj2 (Z.leb_le 4 C) C4) in *. cbv iota in *.
 rewrite !both_iff in *. destruct T as ((T1 & T2) & T3). split;[split;[exact (up_limit T1)|eapply up_above;[nnz..|exact T2]]|].
 destruct r;cbn [lin3ex7_c_y03_num.classT] in T3 |- *;rewrite ?both_iff in T3 |- *;repeat match goal with X:_ /\ _ |- _ => destruct X end;
 repeat split;try assumption;first [eapply up_above;[nnz..|eassumption]|eapply up_under;[nnz..|eassumption]].
Qed.
End Up.
Theorem root_gap_any (w:lin3ex7_pow.Width) k r C : (7<=k)%nat -> @lin3ex7_c_y03_num.rootT w k r C=true -> ~rootGapAt k.
Proof.
 intros K T. apply (root_half 1073741808 eq_refl k K). exists r,C.
 assert (C4:4<=C) by (unfold lin3ex7_c_y03_num.rootT in T;rewrite (scale64 k K) in T;destruct (4<=?C) eqn:E;[apply Z.leb_le;exact E|discriminate T]).
 exact (up_root w k C K C4 r T).
Qed.
