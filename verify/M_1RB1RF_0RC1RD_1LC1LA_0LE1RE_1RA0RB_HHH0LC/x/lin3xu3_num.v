From L3 Require lin3xd0_room.
From L3 Require Import lin3b1_jump lin3e35_hcr lin3e9_unit lin3e17_law lin3e38_sz lin3e105_skel lin3v07_zero lin3e93_sweep lin3e774_residue lin3e772_index lin3e775_seed lin3e775_clock lin3e775_law lin3e775_bill lin3e775_walk lin3e777_child.
From Coq Require Import ZArith Lia.
From L3 Require Import lin3e35_kap lin3e20_zone lin3e9_inv.
Unset Lia Cache.
Unset Nia Cache.
Local Open Scope Z_scope.
Local Opaque p4 lin3e111_marg.BQ KR LpN cK qK.
(* lin3xu3_num: the numbers of the tape left by the shorter child (lin3e775_slot.shortBack), for the whole band 352 X < 15 A <= 472 X and every stopping size n of priceSeek.
   No route, no level: the register size P and the price x are variables. *)
Lemma seek_info : forall n T v, T mod 4=0 -> let '(u,Y,w):=seek n T v in
 (u<=n)%nat /\ Y mod 4=0 /\ (w-v) mod 4=0 /\ v<=w /\ w<=v+Z.max 0 T*(4*scale n-1).
Proof.
 induction n as [|n IH];intros T v M;cbn [seek].
 - split;[lia|]. split;[exact M|]. rewrite Z.sub_diag. split;[reflexivity|]. split;[lia|]. unfold scale. cbn. lia.
 - pose proof (scale_pos n) as S0. pose proof (scaleS n) as S1.
   destruct (Z.ltb_spec T 0) as [Neg|A].
   + split;[lia|]. split;[exact M|]. rewrite Z.sub_diag. split;[reflexivity|]. split;[lia|]. rewrite Z.max_l by lia. lia.
   + assert (M4:(4*T-2*scale (S n)) mod 4=0).
     { rewrite S1. replace (4*T-2*(4*scale n)) with ((T-2*scale n)*4) by ring. apply Z.mod_mul. lia. }
     specialize (IH _ (v+3*T) M4). destruct (seek n (4*T-2*scale (S n)) (v+3*T)) as [[u Y] w].
     destruct IH as (I1 & I2 & I3 & I4 & I5). split;[lia|]. split;[exact I2|]. split.
     * replace (w-v) with (w-(v+3*T)+3*T) by ring. rewrite Z.add_mod,I3 by lia. rewrite Z.mul_mod,M by lia. reflexivity.
     * split;[lia|]. rewrite Z.max_r by lia. rewrite S1.
       assert (B:Z.max 0 (4*T-2*(4*scale n))*(4*scale n-1)<=4*T*(4*scale n-1)) by (apply Z.mul_le_mono_nonneg_r;lia).
       rewrite S1 in I5. lia.
Qed.
(* where the search stops: the register size q = 2P-n, the last sum T negative and at most eight units of n below zero *)
Definition stopAt P n (T:Z) : Prop := (n<=P)%nat /\ (P<=2*n+3)%nat /\ T<0 /\ -8*scale n<=T.
Lemma stop_first P x : 360*scale P<15*chargeAt P x -> switchBand P x ->
 (P<>0)%nat -> priceSeek P x=(P,lowStart P x,KR P-3*x+6) /\ stopAt P P (lowStart P x).
Proof.
 unfold switchBand,priceSeek,stopAt,lowStart. intros Lo Hi P0. split.
 - destruct P as [|p];[lia|]. cbn [seek]. rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
 - pose proof (scale_pos P). lia.
Qed.
Lemma stop_any P h x n T v : 352*scale P<15*chargeAt P x -> switchBand P x -> stopped P h (lowStart P x) n T v -> stopAt P n T.
Proof.
 unfold switchBand,stopAt. intros Lo Hi (L & Lf & (Ck & _ & A) & Ng & Bd & _).
 pose proof (scale_pos n) as N0. split;[lia|]. split;[lia|]. split;[unfold marginSize in Ng;lia|].
 destruct (Nat.eq_dec (P-n) 0) as [E|E].
 - rewrite E in A. change (T=lowStart P x) in A. assert (n=P) by lia. subst n. rewrite A. unfold lowStart. lia.
 - specialize (Bd E). rewrite scaleS in Bd. lia.
Qed.
Lemma square_split P n : (n<=P)%nat -> scale (P+(P-n))*scale n=scale P*scale P.
Proof. intro H. rewrite <-!scale_add. f_equal. lia. Qed.
(* the value of the shorter child's end *)
Lemma even_form P n T : (1<=n<=P)%nat -> let q:=(P+(P-n))%nat in let s:=scale n in
 15*shortE q n T=15*(-32*(s*T))+256*(s*s)-76.
Proof.
 intros N q s. unfold shortE,evenValue,afterValue. change (hdd true) with O. change (Z.of_nat 0+1) with 1.
 assert (E2:16*scale (q+n-2)=scale P*scale P).
 { replace (q+n-2)%nat with ((P-1)+(P-1))%nat by (unfold q;lia). rewrite scale_add.
   replace P with (S (P-1)) at 3 4 by lia. rewrite scaleS. ring. }
 pose proof (cK_closed n) as CK. replace (16^Z.of_nat (S n)) with (16*(s*s)) in CK.
 2:{ unfold s,scale. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. replace 16 with (4*4) at 3 by reflexivity. rewrite Z.pow_mul_l. reflexivity. }
 change (4^Z.of_nat (S n)) with (scale (S n)) in CK. rewrite scaleS in CK. fold s in CK.
 pose proof (pow4_L n) as L. change (4^Z.of_nat (S n)) with (scale (S n)) in L. rewrite scaleS in L. fold s in L.
 pose proof (square_split P n ltac:(lia)) as Sq. fold q s in Sq. rewrite scaleS. fold s.
 set (l:=Z.of_N (LpN n)) in *. set (c:=cK n) in *. set (z:=scale (q+n-2)) in *. set (sq:=scale q) in *.
 assert (Ls:s*(3*l)=s*(4*s-1)) by (f_equal;lia).
 replace (15*(2048*z*1+12-32*(s*(T+4*sq+6*l-6)-c))) with
   (1920*(16*z)+180-480*(s*T)-1920*(sq*s)-960*(s*(3*l))+2880*s+32*(15*c)) by ring.
 rewrite CK,Ls,E2,Sq. ring.
Qed.
Lemma rN_of g r : (r<4)%nat -> (rN g=r <-> Z.of_N g mod 4=Z.of_nat r).
Proof.
 intro H. unfold rN. split;intro E.
 - rewrite <-E,N_nat_Z,N2Z.inj_mod. reflexivity.
 - apply Nat2Z.inj. rewrite N_nat_Z,N2Z.inj_mod. exact E.
Qed.
Lemma cost_form P n T : lin3e39_sz.ChSz P -> (n<=P)%nat -> shortCost (P+(P-n)) n T=shortE (P+(P-n)) n T+6*Z.of_nat P+12.
Proof.
 intros (_ & K1 & _) N. unfold shortCost. cbv zeta. replace (P+(P-n)+n+3)%nat with (S (2*P+2)) by lia.
 rewrite lin3e35_cst.psiE_gen. pose proof (lin3e35_cst.cOv_gen (2*P+2)) as C.
 replace (S (2*P+2)) with (2*P+3)%nat in C |- * by lia. rewrite K1 in C. lia.
Qed.
(* the square of the stopping scale is at least X/16 *)
Lemma stop_square P n : (P mod 4=0)%nat -> (n<=P)%nat -> (P<=2*n+3)%nat -> scale P<=16*(scale n*scale n) /\ scale n<=scale P.
Proof.
 intros M L U. split.
 - rewrite <-scale_add. change 16 with (scale 2). rewrite <-scale_add. unfold scale. apply Z.pow_le_mono_r;[lia|].
   pose proof (Nat.div_mod P 4 ltac:(lia)). lia.
 - unfold scale. apply Z.pow_le_mono_r;lia.
Qed.
Lemma pnx_big P : p4 (Pnx P)=65536*((scale P*scale P)*(scale P*scale P)).
Proof.
 rewrite p4_eq. change (4^Z.of_nat (Pnx P)) with (scale (Pnx P)). unfold Pnx.
 replace (4*P+8)%nat with (((P+P)+(P+P))+8)%nat by lia. rewrite !scale_add. change (scale 8) with 65536. ring.
Qed.
Lemma token_form P n T : (1<=n<=P)%nat -> let q:=(P+(P-n))%nat in
 3*shortToken q n T=3*shortE q n T+8*scale n-32-6*Z.of_nat (n-1)-3*T-6*Z.of_nat q+30+6*Z.of_nat (2*P+3).
Proof.
 intros N q. unfold shortToken. pose proof (qK_closed (n-1)) as Q. change (4^Z.of_nat (S (S (n-1)))) with (scale (S (S (n-1)))) in Q.
 replace (S (S (n-1))) with (S n) in Q by lia. rewrite scaleS in Q. replace (q+n+3)%nat with (2*P+3)%nat by (unfold q;lia). lia.
Qed.
Lemma low_four P x : (2<=P)%nat -> lowStart P x mod 4=0.
Proof.
 intro H. unfold lowStart,chargeAt. replace P with (S (P-1)) at 1 by lia. rewrite scaleS.
 replace (24*(4*scale (P-1))-(12*Z.of_nat P+16+4*x)) with ((24*scale (P-1)-3*Z.of_nat P-4-x)*4) by ring. apply Z.mod_mul. lia.
Qed.
(* the two markers in front of the frozen word and the cost taken from the fee *)
Definition marksOK P (C0 G:N) : Prop :=
 (rN C0=3%nat /\ p4 P<=Z.of_N C0<=64*p4 (Pnx P)) /\ (rN G=0%nat /\ p4 P<=Z.of_N G<=64*p4 (Pnx P)).
Theorem back_marks P x n T v : RegSz P -> lin3e39_sz.ChSz P -> (P mod 4=0)%nat -> x mod 4=3 -> 0<=x -> 352*scale P<15*chargeAt P x -> switchBand P x ->
 priceSeek P x=(n,T,v) -> stopAt P n T -> let q:=(P+(P-n))%nat in let cost:=shortCost q n T in
 marksOK P (Z.to_N (v-2)) (Z.to_N (shortToken q n T-2)) /\
 0<=cost<=274*(scale P*scale P) /\ cost mod 4=0 /\ 15*cost=480*(scale n*(-T))+256*(scale n*scale n)+90*Z.of_nat P+104.
Proof.
 intros R Ch M4 X3 X0 Lo Hi Sk (S1 & S2 & S3 & S4) q cost. unfold switchBand in Hi.
 pose proof (A_big P R) as Bg. pose proof (KR_R P R) as KE. pose proof (L_A P R) as LA. pose proof (n_A P R) as NA. pose proof (proj1 R) as P0.
 change (4^Z.of_nat P) with (scale P) in *. set (X:=scale P) in *.
 destruct (stop_square P n M4 S1 S2) as (Sq & Sl). fold X in Sq,Sl.
 pose proof (even_form P n T ltac:(lia)) as EF. cbv zeta in EF. fold q in EF.
 pose proof (token_form P n T ltac:(lia)) as TF. cbv zeta in TF. fold q in TF.
 pose proof (cost_form P n T Ch S1) as CF. fold q in CF.
 pose proof (scale_pos n) as N0. set (s:=scale n) in *. set (E:=shortE q n T) in *.
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (U2:X*X<=X*X*(X*X)) by (rewrite <-(Z.mul_1_r (X*X)) at 1;apply Z.mul_le_mono_nonneg_l;clear - XX Bg;lia).
 assert (SX:s*s<=X*X) by (apply Z.mul_le_mono_nonneg;clear - N0 Sl;lia).
 assert (ST:s<=s*(-T) /\ s*(-T)<=8*(s*s)).
 { split;[rewrite <-(Z.mul_1_r s) at 1;apply Z.mul_le_mono_nonneg_l;lia|]. replace (8*(s*s)) with (s*(8*s)) by ring. apply Z.mul_le_mono_nonneg_l;lia. }
 replace (-32*(s*T)) with (32*(s*(-T))) in EF by ring.
 pose proof (seek_info P (lowStart P x) (KR P-3*x+6) (low_four P x ltac:(lia))) as I. unfold priceSeek in Sk. rewrite Sk in I.
 destruct I as (_ & T4 & V4 & Vl & Vu). change (scale P) with X in Vu.
 assert (Lw:Z.max 0 (lowStart P x)<=X) by (unfold lowStart;fold X;lia).
 assert (Vu2:v<=KR P-3*x+6+X*(4*X-1)).
 { refine (Z.le_trans _ _ _ Vu _). apply Z.add_le_mono_l. apply Z.mul_le_mono_nonneg_r;lia. }
 replace (X*(4*X-1)) with (4*(X*X)-X) in Vu2 by ring.
 assert (Ae:chargeAt P x=12*Z.of_nat P+16+4*x) by reflexivity. rewrite Ae in Lo,Hi.
 assert (P4e:p4 P=X) by (rewrite p4_eq;reflexivity).
 assert (E4:E mod 4=0).
 { unfold E,shortE,evenValue. change (hdd true) with O. change (Z.of_nat 0+1) with 1.
   match goal with |- (2048*?a*1+12-32*?b) mod 4=0 => replace (2048*a*1+12-32*b) with ((512*a+3-8*b)*4) by ring end. apply Z.mod_mul. lia. }
 assert (Tk:shortToken q n T mod 4=2).
 { unfold shortToken. fold E. destruct (lin3v04_res.qK_res (n-1)) as [c Qc]. rewrite Qc. clear - E4 T4 S1 P0 S2. unfold q. lia. }
 assert (Md:exists z,Z.of_nat P=4*z).
 { apply Nat.Lcm0.mod_divide in M4. destruct M4 as [z Ez]. exists (Z.of_nat z). lia. }
 assert (NN:0<=Z.of_nat (n-1)<=Z.of_nat P /\ Z.of_nat (2*P+3)=2*Z.of_nat P+3 /\ Z.of_nat q<=2*Z.of_nat P) by (unfold q;lia).
 split;[|unfold cost;rewrite CF;split;[lia|split;[|lia]]].
 - unfold marksOK. rewrite P4e,pnx_big. fold X.
   split;split.
   + apply (rN_of _ 3%nat ltac:(lia)). rewrite Z2N.id by lia. change (Z.of_nat 3) with 3. destruct Md as [z Md]. clear - V4 X3 KE Md. lia.
   + rewrite Z2N.id by lia. lia.
   + apply (rN_of _ 0%nat ltac:(lia)). rewrite Z2N.id by lia. change (Z.of_nat 0) with 0. clear - Tk. lia.
   + rewrite Z2N.id by lia. lia.
 - destruct Md as [z Md]. clear - E4 Md. lia.
Qed.
(* no older word behind: the rest of a rich fee holds the frozen child word (register size p = 2P+2) and leaves a payable gap *)
Definition restOK P (g1:N) (r:nat) : Prop :=
 (bnE (2*P+2)<=g1)%N /\ rN (g1-bnE (2*P+2))=r /\ p4 P<=Z.of_N (g1-bnE (2*P+2))<=64*p4 (Pnx P).
Lemma need_form P : RegSz P -> lin3e39_sz.ChSz P -> 3*Z.of_N (bnE (2*P+2))=512*(scale P*scale P)-18*Z.of_nat P-20.
Proof.
 intros R Ch. rewrite (lin3xd0_room.bnE_form P Ch ltac:(pose proof (proj1 R);lia)).
 pose proof (pow4_L (2*P+2)) as E. change (4^Z.of_nat (S (2*P+2))) with (scale (S (2*P+2))) in E.
 replace (S (2*P+2)) with ((P+P)+3)%nat in E by lia. rewrite !scale_add in E. change (scale 3) with 64 in E. lia.
Qed.
Theorem rest_ok P fee cost : RegSz P -> lin3e39_sz.ChSz P -> (P mod 4=0)%nat ->
 446*(scale P*scale P)<=Z.of_N fee -> Z.of_N fee<=64*p4 (Pnx P) -> rN fee=3%nat -> 0<=cost<=274*(scale P*scale P) -> cost mod 4=0 ->
 restOK P (Z.to_N (Z.of_N fee-4-cost)) 3.
Proof.
 intros R Ch M4 Fl Fu Fr Cb C4. pose proof (need_form P R Ch) as Nd. pose proof (A_big P R) as Bg. pose proof (n_A P R) as NA.
 change (4^Z.of_nat P) with (scale P) in *. set (X:=scale P) in *. assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (P4e:p4 P=X) by (rewrite p4_eq;reflexivity). apply (rN_of _ 3%nat ltac:(lia)) in Fr. change (Z.of_nat 3) with 3 in Fr.
 set (b:=bnE (2*P+2)) in *. pose proof (N2Z.is_nonneg b) as B0.
 assert (Rv:Z.of_N (Z.to_N (Z.of_N fee-4-cost))=Z.of_N fee-4-cost) by (apply Z2N.id;lia). unfold restOK. fold b. rewrite P4e.
 assert (Le:(b<=Z.to_N (Z.of_N fee-4-cost))%N) by (apply N2Z.inj_le;rewrite Rv;lia).
 assert (Md:exists z,Z.of_nat P=4*z).
 { apply Nat.Lcm0.mod_divide in M4. destruct M4 as [z Ez]. exists (Z.of_nat z). lia. }
 split;[exact Le|]. rewrite N2Z.inj_sub,Rv by exact Le. split;[|lia].
 apply (rN_of _ 3%nat ltac:(lia)). rewrite N2Z.inj_sub,Rv by exact Le. change (Z.of_nat 3) with 3. destruct Md as [z Md]. clear - Nd Fr C4 Md. lia.
Qed.
Lemma hold_big P G a : RegSz P -> lin3e288_reserve.rich P G -> 0<=a -> 4000*(scale P*scale P)<=Z.of_N (lin3e288_reserve.hold P G a).
Proof.
 intros R Rich A. unfold lin3e288_reserve.rich in Rich. rewrite p4_eq in Rich. change (4^Z.of_nat P) with (scale P) in Rich.
 pose proof (L_A P R) as LA. pose proof (A_big P R) as Bg. pose proof (LpN_lin P) as LB. change (4^Z.of_nat P) with (scale P) in LA,Bg.
 unfold lin3e288_reserve.hold,lin3e227_upper.tollL,gz. rewrite (KR_R P R),(UoN_R P R),(KdC_R P R).
 set (X:=scale P) in *. assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (T:forall u v:Z,u<=v -> u<=Z.of_N (Z.to_N v)) by (clear;intros;lia). apply T. lia.
Qed.
