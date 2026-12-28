(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle d18_to_d26_hand e107_to_e472_return e111_conv_to_int e122_to_i44_rear e131_to_f79_base e134_to_i06_rear
 e15_to_e17_bval e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf e318_to_i23_rows e331_to_e709_stage e35_to_e702_origin e37_to_e127_toti
 e38_to_e239_charge e39_to_w48_pow e445_to_i49_final e478_to_e478_gen e54_to_e90_res e556_to_i44_tape e702_to_xd9_head e724_to_xv5_poly e772_bounds_to_bounds
 e774_to_e775_base e774_to_xu9_res e9_to_e16_pi f10_to_f10_stage f57_to_xw7_clock r_to_t_count v07_to_xw2_touch w58_to_xw2_room.
From L3 Require lin3f80_f26_generic.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3h95_scale.
Import lin3e9_inv lin3e20_zone lin3e35_kap lin3e35_hcr lin3e38_k2 lin3e38_lvl lin3e41_tow lin3e111_marg lin3e714_train lin3e725_tag lin3f27_link lin3f56_lean
 lin3f57_clear lin3e318_three lin3e39_inst lin3f62_scale.
Lemma root_residue k t : (3<=k)%nat -> (2*S t<=PbK k)%nat -> (kapT k 0+(lamT 0-1)*c2z k) mod mZ t=0.
Proof. intros K T. exact (res_tower k t 0 K T). Qed.
Theorem root_scale_ok k : (4<=k)%nat -> scaleOK (PL k 1) (c2z k) (8*k+64).
Proof.
 intros K y Y. pose proof (P_u k ltac:(lia)) as F. pose proof (lK_Z k ltac:(lia)) as G.
 assert (Y3:(y<=lin3e714_train.limit (PL k 3))%nat).
 { refine (Nat.le_trans _ _ _ Y (lin3f27_link.limit_mono _ _ _)). cbn [PL]. unfold Pnx. lia. }
 pose proof (third_poly k y K Y3) as B.
 assert (D:4^Z.of_nat (8*k+64)=2^128*(4^Z.of_nat k)^8).
 { rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z.pow_add_r by lia.
   rewrite (Z.mul_comm (Z.of_nat 8)),Z.pow_mul_r by lia. change (Z.of_nat 64) with 64. change (Z.of_nat 8) with 8. ring. }
 rewrite D. set (X:=4^Z.of_nat k) in *.
 assert (E:X<=X^8) by (rewrite <-(Z.pow_1_r X) at 1;apply Z.pow_le_mono_r;lia).
 set (X8:=X^8) in *. set (q:=BQ y) in *.
 unfold c2z. fold X. cbn [PL]. unfold Pnx. clearbody X8 q. clear - B E F G K X;lia.
Qed.
Theorem root_lean d r k (u0:nat) :
 (5<=k)%nat -> dP d=PL k 1 -> dlam d=lamT 0 -> dkap d=kapT k 0 ->
 plainRow d r -> rapid d -> (2*(8*k+64)<=u0)%nat ->
 clearOK d r u0 /\ paidOK d r u0 /\ midOK d r u0 /\ leanOK d r u0.
Proof.
 intros K EP EL EK A Rp U0. destruct (exponent_room k ltac:(lia)) as [Cap _].
 assert (AP:(8*k+64<=PL k 1)%nat) by (cbn [PL];unfold Pnx,PK,PbK in *;lia).
 assert (Dv:(4|dlam d)) by (exists 17079353344;rewrite EL;reflexivity).
 assert (Cl:clearOK d r u0).
 { refine (clear_fast d r (c2z k) (8*k+64) (PbK k) u0 1 (8*k+64) A Dv _ Cap ltac:(rewrite EP;exact AP) ltac:(lia) U0
     ltac:(rewrite EP;exact (root_scale_ok k (PeanoNat.Nat.lt_le_incl 4 _ K)))).
   intros t T. rewrite EL,EK. exact (root_residue k t ltac:(lia) T). }
 exact (conj Cl (lean_triple d r u0 A Rp ltac:(lia) Cl)).
Qed.
Local Opaque lamT kapT.
End lin3h95_scale.

Module lin3x11_debris.
Import Individual62 lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Lemma p4_mono a b : a<=b -> (p4 a<=p4 b)%Z.
Proof. intro H. rewrite !p4_eq. apply Z.pow_le_mono_r;lia. Qed.
End lin3x11_debris.

Module lin3xu3_num.
(* the numbers of the tape left by the shorter child, for the whole band 352 X < 15 A <= 472 X and every stopping size n of priceSeek.
   No route, no level: the register size P and the price x are variables. *)
Import lin3b1_jump lin3e35_hcr lin3e9_unit lin3e17_law lin3e38_sz lin3e105_skel lin3v07_zero lin3e93_sweep lin3e774_residue lin3e772_index
 lin3e775_seed lin3e775_clock lin3e775_law lin3e775_bill lin3e775_walk lin3e777_child lin3e35_kap lin3e20_zone lin3e9_inv.
Local Opaque p4 KR LpN cK.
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
     * replace (w-v) with (w-(v+3*T)+3*T) by ring. rewrite Z.add_mod,I3 by (clear;lia). rewrite Z.mul_mod,M by (clear; lia). reflexivity.
     * split;[lia|]. rewrite Z.max_r by lia. rewrite S1.
       assert (B:Z.max 0 (4*T-2*(4*scale n))*(4*scale n-1)<=4*T*(4*scale n-1)) by (apply Z.mul_le_mono_nonneg_r;(first [clear - A M S0 S1; lia | clear - S0; lia | lia])).
       rewrite S1 in I5. clear - I5 B;lia.
Qed.
(* where the search stops: the register size q = 2P-n, the last sum T negative and at most eight units of n below zero *)
Definition stopAt P n (T:Z) : Prop := (n<=P)%nat /\ (P<=2*n+3)%nat /\ T<0 /\ -8*scale n<=T.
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
 pose proof (token_form P n T ltac:((clear - P0 S1 S2 q; lia))) as TF. cbv zeta in TF. fold q in TF.
 pose proof (cost_form P n T Ch S1) as CF. fold q in CF.
 pose proof (scale_pos n) as N0. set (s:=scale n) in *. set (E:=shortE q n T) in *.
 assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (U2:X*X<=X*X*(X*X)) by (rewrite <-(Z.mul_1_r (X*X)) at 1;apply Z.mul_le_mono_nonneg_l;clear - XX Bg;lia).
 assert (SX:s*s<=X*X) by (apply Z.mul_le_mono_nonneg;clear - N0 Sl;lia).
 assert (ST:s<=s*(-T) /\ s*(-T)<=8*(s*s)).
 { split;[rewrite <-(Z.mul_1_r s) at 1;apply Z.mul_le_mono_nonneg_l;(clear - N0 S3 s;lia)|]. replace (8*(s*s)) with (s*(8*s)) by ring. apply Z.mul_le_mono_nonneg_l;(clear - N0 S4 s;lia). }
 replace (-32*(s*T)) with (32*(s*(-T))) in EF by ring.
 pose proof (seek_info P (lowStart P x) (KR P-3*x+6) (low_four P x ltac:((clear - P0; lia)))) as I. unfold priceSeek in Sk. rewrite Sk in I.
 destruct I as (_ & T4 & V4 & Vl & Vu). change (scale P) with X in Vu.
 assert (Lw:Z.max 0 (lowStart P x)<=X) by (unfold lowStart;fold X;(clear - Bg Lo X; lia)).
 assert (Vu2:v<=KR P-3*x+6+X*(4*X-1)).
 { refine (Z.le_trans _ _ _ Vu _). apply Z.add_le_mono_l. apply Z.mul_le_mono_nonneg_r;(first [clear - Bg Lw X; lia | clear - Bg X; lia | clear - Lw X; lia | lia]). }
 replace (X*(4*X-1)) with (4*(X*X)-X) in Vu2 by ring.
 assert (Ae:chargeAt P x=12*Z.of_nat P+16+4*x) by reflexivity. rewrite Ae in Lo,Hi.
 assert (P4e:p4 P=X) by (rewrite p4_eq;reflexivity).
 assert (E4:E mod 4=0).
 { unfold E,shortE,evenValue. change (hdd true) with O. change (Z.of_nat 0+1) with 1.
   match goal with |- (2048*?a*1+12-32*?b) mod 4=0 => replace (2048*a*1+12-32*b) with ((512*a+3-8*b)*4) by ring end. apply Z.mod_mul. (clear; lia). }
 assert (Tk:shortToken q n T mod 4=2).
 { unfold shortToken. fold E. destruct (lin3v04_res.qK_res (n-1)) as [c Qc]. rewrite Qc. clear - E4 T4 S1 P0 S2. unfold q. clear - E E4 P0 S2 T4;lia. }
 assert (Md:exists z,Z.of_nat P=4*z).
 { apply Nat.Lcm0.mod_divide in M4. destruct M4 as [z Ez]. exists (Z.of_nat z). (clear - E E4 Ez T4 TF Tk q s; lia). }
 split;[|unfold cost;rewrite CF;split;[(clear - S3 S4 NA EF XX SX ST;lia)|split;[|(clear - EF;lia)]]].
 - unfold marksOK. rewrite P4e,pnx_big. fold X.
   split;split.
   + apply (rN_of _ 3%nat ltac:(clear;lia)). rewrite Z2N.id by (clear - Hi KE LA Vl;lia). change (Z.of_nat 3) with 3. destruct Md as [z Md]. clear - V4 X3 KE Md. lia.
   + rewrite Z2N.id by (clear - Hi KE LA Vl;lia). (clear - Lo Hi KE LA U2 Vl Vu2;lia).
   + apply (rN_of _ 0%nat ltac:(clear;lia)). rewrite Z2N.id by (clear - Bg E E4 EF Hi LA Lo NA P0 S1 S2 S3 S4 ST Sq T4 TF Tk X X3 q s; lia). change (Z.of_nat 0) with 0. clear - Tk. lia.
   + rewrite Z2N.id by (clear - Bg E E4 EF Hi LA Lo NA P0 S1 S2 S3 S4 ST Sq T4 TF Tk X X3 q s; lia). (clear - Bg E E4 EF LA NA P0 S1 S2 S3 S4 ST SX Sl Sq T4 TF Tk U2 X XX q s; lia).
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
 intros R Ch M4 Fl Fu Fr Cb C4. pose proof (need_form P R Ch) as Nd. pose proof (A_big P R) as Bg.
 change (4^Z.of_nat P) with (scale P) in *. set (X:=scale P) in *. assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (P4e:p4 P=X) by (rewrite p4_eq;reflexivity). apply (rN_of _ 3%nat ltac:(lia)) in Fr. change (Z.of_nat 3) with 3 in Fr.
 set (b:=bnE (2*P+2)) in *.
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
 pose proof (L_A P R) as LA. pose proof (A_big P R) as Bg. change (4^Z.of_nat P) with (scale P) in LA,Bg.
 unfold lin3e288_reserve.hold,lin3e227_upper.tollL,gz. rewrite (KR_R P R),(UoN_R P R),(KdC_R P R).
 set (X:=scale P) in *. assert (XX:1000000*X<=X*X) by (apply Z.mul_le_mono_nonneg_r;lia).
 assert (T:forall u v:Z,u<=v -> u<=Z.of_N (Z.to_N v)) by (clear;intros;lia). apply T. lia.
Qed.
End lin3xu3_num.

Module lin3xu3_core.
(* The reading behind the shorter child, for every route.
   Tape: two markers C0 and G, the frozen child word of size 2P+2 (WOv (2P+3)), the rest g1 of the fee; then either nothing more of this row (case I) or the older frozen word of size 2P+3 (case II).
   x = the head digit the register carries on KE / KV: x = 1 on the pinch, the fold and the line , x = 0 on the child.  No stop, no root, no row, no level. *)
Import Individual62 lin3f27_link lin3e131_foldw lin3e714_train lin3e714_reserve lin3i03_meter lin3b2_rle lin3e20_zone lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque p4.
Lemma nilX s : StepM s (fun r=>r) 0 s.
Proof. exact (trainM_ok [] s s eq_refl). Qed.
(* the head digit behind an exit *)
Definition digit (f:lin3f27_link.front) x := match f with lin3f27_link.F1 => 1-x | _ => x end.
(* the older frozen word (size 2P+3) *)
Notation lone_word := lin3v23_word.lone_word.
(* the register in front of the two markers: KE at size q, or (behind a tight row) KV at size q+1 *)
Definition frontX (x:nat) mg P q s : Prop := margin mg (p4 P) KE x q 3 s \/ margin mg (p4 P) KV x (S q) 3 s.
(* ---- the reading of a slot, one form for every register.   x = 0 : the child;   x = 1 : pinch, fold and line.
   at0   : the register on a front, residue 3 (at 0 it is lin3f27_link.frontAt, at 1 lin3i42_link.stateG);
   readG : from the arrival A (sizes y, room Rm) the slot S0 is read, exit front f, the margin raised by one, at most hi sizes more;
   eRead : from KE, or from KV one size later;   f1Read : from the front F1;   both with growth and room 4P+13. *)
Definition at0 (x:nat) mg P f q s : Prop := margin mg (p4 P) (lin3f27_link.fK f) (digit f x) q 3 s.
Definition readG (A:nat->sst->Prop) (x hi Rm P:nat) mg f (S0:list run->list run) : Prop := forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+Rm<=limit P -> A y s ->
 exists o l e y1,StepM s o l e /\ at0 x (mg+1) (Pnx P) f y1 e /\ y<=y1+1 /\ y1<=y+hi /\ forall R,den (S0 R) 0inf=o (den R 0inf).
Definition eRead x P mg f S0 : Prop := readG (frontX x mg P) x (4*P+13) (4*P+13) P mg f S0.
Definition f1Read x P mg f S0 : Prop := readG (at0 x mg P lin3f27_link.F1) x (4*P+13) (4*P+13) P mg f S0.
Lemma read_more A x hi Rm hi' Rm' P mg f S0 : hi<=hi' -> Rm<=Rm' -> readG A x hi Rm P mg f S0 -> readG A x hi' Rm' P mg f S0.
Proof. intros H1 H2 Rd y s Lo Hi H. destruct (Rd y s Lo ltac:(lia) H) as (o & l & e & y1 & S1 & M & Y1 & Y2 & D). exists o,l,e,y1. split;[exact S1|]. split;[exact M|]. split;[exact Y1|]. split;[lia|exact D]. Qed.
Lemma read_as A x hi Rm P mg f S0 S1 : (forall R,S1 R=S0 R) -> readG A x hi Rm P mg f S0 -> readG A x hi Rm P mg f S1.
Proof. intros E Rd y s Lo Hi H. destruct (Rd y s Lo Hi H) as (o & l & e & y1 & Run & M & Y1 & Y2 & D). exists o,l,e,y1. split;[exact Run|]. split;[exact M|]. split;[exact Y1|]. split;[exact Y2|]. intro R. rewrite E. exact (D R). Qed.
(* from a reading with the exact growth gr *)
Lemma exact_read A x gr P mg f S0 : gr<=4*P+13 -> (forall y s,Z.to_nat (mg-536870912)+(Pnx P+36)<=y -> y+4*P+13<=limit P -> A y s ->
 exists o l e,StepM s o l e /\ at0 x (mg+1) (Pnx P) f (y+gr) e /\ forall R,den (S0 R) 0inf=o (den R 0inf)) -> readG A x (4*P+13) (4*P+13) P mg f S0.
Proof. intros G Rd y s Lo Hi H. destruct (Rd y s Lo ltac:(lia) H) as (o & l & e & S1 & M & D). exists o,l,e,(y+gr). split;[exact S1|]. split;[exact M|]. split;[lia|]. split;[lia|exact D]. Qed.
End lin3xu3_core.

Module lin3xu9_visit.
(* The cascade visit with its sizes, over any residue: lin3xu9_cast.visitBG / visitHG plus the ranges of the markers, of the value and of the number of markers left. endSizes P lo hi ws n T v collects them for lin3xu9_price.marker_trail. *)
Import lin3e17_law lin3e772_index lin3e525_tick lin3e775_seed lin3e775_law lin3xu2_fall lin3xu2_core lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump
 lin3s7_blk lin3e9_unit lin3e17_abs lin3e17_val lin3d27_death lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock lin3e775_drop lin3e775_base
 lin3e775_clock lin3xu2_seed lin3xu2_seek lin3xu9_res lin3xu9_cast lin3xu9_mark.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR.
Definition endSizes P lo hi ws n T v := (P<=2*n+3)%nat /\ -T<=8*scale P /\ T mod 4=0 /\ Forall (fun m=>lo<=m<=hi) (ws++[v]).
Lemma low_mod P x : (1<=P)%nat -> lowStart P x mod 4=0.
Proof.
 intro H. unfold lowStart,chargeAt. replace (24*scale P-(12*Z.of_nat P+16+4*x)) with ((6*scale P-3*Z.of_nat P-4-x)*4) by lia. apply Z.mod_mul. lia.
Qed.
Lemma later_head j q n T v : let '(ws,(_,_,_,w)):=later j q n T v in List.hd w ws=v.
Proof.
 destruct j as [|j];cbn [later];[reflexivity|].
 destruct (seek n (T+2*scale (S q)) (6*Z.of_N (LpN q)+2)) as [[u Y] w0]. destruct (later j (q-1+(n-u)) u Y w0) as [ws [[[q1 u1] Y1] w1]]. reflexivity.
Qed.
Section Sizes.
Variable Rq : nat->nat->Z->Prop.
Hypothesis HR : Residue Rq.
Theorem slot_visit P h x a b e j lo hi :
 RegSz P -> (2<=h)%nat -> (h+j<P)%nat -> fam Rq P h x -> lin3xt9_core.ddSlot P x e a b -> onStrip P j x ->
 lo<=6*Z.of_N (LpN (P-j))+2 -> lo<=KR P-3*x+6 -> KR P-3*x+6+3*scale P<=hi -> 6*Z.of_N (LpN P)+2+3*scale P<=hi ->
 let '(ws,(q,n,T,v)):=cascade P j x in
 fallsTo P j x ws q n T v /\ childOf (pos P a b (sixGap P-e) P) ws q n T v /\ endSizes P lo hi ws n T v /\ KR P-3*x+6<=List.hd v ws.
Proof.
 intros Rg H2 J W Slot Str Lo Lv Hv Hi. pose proof Str as [Top Slope]. pose proof Slot as [E0 C]. pose proof (raise_nonneg j P) as Rn.
 pose proof (visitBG Rq HR P h x a b e j Rg H2 J W Slot Str) as Vis.
 assert (High:352*scale P<15*chargeAt P x) by (unfold lowStart in Top;lia).
 destruct (lin3exk_contact.low_root P x a b e Rg E0 High C) as (E & U & B & I).
 pose proof (cascade_runG Rq HR P h x j a b (sixGap P-e) H2 W J Top E U B I (proj1 (proj2 C))) as Run.
 pose proof (W _ (reseed_start P h x)) as Sd. pose proof (scale_pos P) as Xp.
 assert (Tr:track P (lowStart P x) 0 P (lowAim P a (sixGap P-e))) by (rewrite E;apply track_first;lia).
 assert (Cap:lowAim P a (sixGap P-e)<scale (S (S P))) by (rewrite E,!scaleS;lia).
 pose proof (seek_lowG Rq HR P h _ P Sd ltac:(lia) P O P a b (sixGap P-e) Tr ltac:(lia) ltac:(lia) Cap B (proj1 (proj2 C)) ltac:(rewrite E;exact I)) as F.
 cbv zeta in F. rewrite E,U in F.
 pose proof (seek_edge P (lowStart P x) (KR P-3*x+6) (low_mod P x ltac:(lia))) as Se.
 pose proof (seek_sizeU P (lowStart P x) (KR P-3*x+6) ltac:(lia) (low_mod P x ltac:(lia))) as Sz.
 unfold cascade,priceSeek in *. destruct (seek P (lowStart P x) (KR P-3*x+6)) as [[n0 T0] v0].
 destruct F as [St _]. destruct Se as [Se Sm]. destruct Sz as [_ Sz].
 assert (N0:(h<n0<=P)%nat) by (unfold halted in St;tauto).
 assert (Ed:edge P n0 T0) by (split;[destruct Se as [(A & _)|A];[left;exact A|right;exact A]|apply Sm;lia]).
 pose proof (later_marks Rq HR P h lo hi H2 Hi j P _ n0 T0 v0 (fam_all Rq P h x _ W (reseed_start P h x)) ltac:(lia) St Top Ed Lo ltac:(lia)) as M.
 pose proof (later_head j (P+(P-n0)) n0 T0 v0) as Hh.
 destruct (later j (P+(P-n0)) n0 T0 v0) as [ws [[[q n] T] v]].
 destruct Vis as [V1 V2]. destruct Run as (St2 & _). destruct M as (M1 & M2 & M3).
 rewrite (raise_last j P),Z.add_assoc in Slope by lia.
 destruct (last_small P h _ (P-j) n T v ltac:(lia) St2 M3 Slope) as [T8 Nl].
 split;[exact V1|]. split;[exact V2|]. split;[|rewrite Hh;lia].
 split;[exact Nl|]. split;[exact T8|]. split;[exact (proj2 M3)|]. apply Forall_app. split;[exact M1|constructor;[exact M2|constructor]].
Qed.
Theorem high_visit P h x a b G i lo hi :
 (2<=h)%nat -> (h+S i<P)%nat -> fam Rq P h x -> highSlot P x a b G -> onStrip P (S i) x ->
 lo<=6*Z.of_N (LpN (P-S i))+2 -> lo<=KR P-3*x+6<=hi -> 6*Z.of_N (LpN P)+2+3*scale P<=hi ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 fallsTo P (S i) x (sixLabel P::ws) q n T v /\ childOf (pos (P-1) a b G P) ws q n T v /\ endSizes P lo hi ws n T v.
Proof.
 intros H2 J W Slot Str Lo Lv Hi. pose proof Str as [Top Slope]. pose proof (raise_nonneg i (P-1)) as Rn.
 pose proof (visitHG Rq HR P h x a b G i H2 J W Slot Str) as Vis.
 pose proof (cascadeH_runG Rq HR P h x i a b G H2 W J Top Slot) as Run.
 destruct Slot as (G6 & Ha & Ng & E & U). pose proof Top as Top1. cbn [raise] in Top1.
 set (s:=lowStart P x+2*scale (S P)) in *.
 assert (Rs:reseed P h x s) by (apply reseed_add;[apply reseed_start|lia]).
 pose proof (W _ Rs) as Sd.
 assert (Tr:track P s 0 P s) by (apply track_first;lia).
 pose proof (far_enough _ _ _ _ _ _ (proj1 Sd) (proj1 Tr) ltac:(lia) Ng) as N0'.
 pose proof (reserve_big P (P-1) s ltac:(lia) N0') as Rv.
 assert (St:halted P h s (P-1) P s (KR P-3*x+6)).
 { unfold halted. replace (P-P)%nat with 0%nat by lia. rewrite Nat.add_0_r.
   split;[lia|]. split;[exact Tr|]. split;[exact N0'|]. split;[rewrite <-U;unfold label;lia|]. split;[exact Rv|]. apply child_shift;lia. }
 assert (Ed:edge P P s) by (split;[left;reflexivity|apply mod4_add;[exact (low_mod P x ltac:(lia))|apply scale_mod;lia]]).
 pose proof (later_marks Rq HR P h lo hi H2 Hi i (P-1) _ P s (KR P-3*x+6) (fam_all Rq P h x _ W Rs) ltac:(lia) St ltac:(unfold s;lia) Ed
   ltac:(replace (P-1-i)%nat with (P-S i)%nat by lia;exact Lo) Lv) as M.
 unfold cascadeH in *. fold s in Vis,Run |- *. rewrite (seek_neg P s _ Ng) in *.
 destruct (later i (P-1+(P-P)) P s (KR P-3*x+6)) as [ws [[[q n] T] v]].
 destruct Vis as [V1 V2]. destruct Run as (St2 & _). destruct M as (M1 & M2 & M3).
 rewrite (raise_last (S i) P),Z.add_assoc in Slope by lia.
 destruct (last_small P h _ (P-S i) n T v ltac:(lia) St2 M3 Slope) as [T8 Nl].
 split;[exact V1|]. split;[exact V2|].
 split;[exact Nl|]. split;[exact T8|]. split;[exact (proj2 M3)|]. apply Forall_app. split;[exact M1|constructor;[exact M2|constructor]].
Qed.
End Sizes.
End lin3xu9_visit.

Module lin3xv7_num.
(* The numbers of the ladder lin3xu2_core.cascade at any rung j. A rung is a strip j of lin3xu2_core (15 A between (512 - 160/4^j) X and (512 - 40/4^j)
   X). Its last state is the strip-0 state of the lowered price lowered P j x, so the numbers of lin3xu3_num apply to it:
   shortE_strip: the value of the short child does not depend on the rung;
   rung_token : the last gap, residue 0 mod 4, at least X;
   rung_rest : the room behind the word grows with the rung: if the rest of the fee holds the word of rung 0 it holds the word of rung j. *)
Import lin3e772_index lin3e775_seed lin3e775_law lin3xu2_core lin3r_rules lin3b1_jump lin3e9_unit lin3e20_zone lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz
 lin3e774_residue lin3e775_clock lin3e775_walk lin3xu2_seed lin3e777_child lin3xu9_mark lin3xu3_num.
Local Notation scale := lin3e774_residue.scale.
Local Notation p4 := lin3e93_sweep.p4.
Local Notation BQ := lin3e111_marg.BQ.
Local Notation bnE := lin3v07_zero.bnE.
Local Notation rN := lin3e105_skel.rN.
Local Opaque KR lin3e111_marg.BQ lin3e93_sweep.p4 LpN.
Lemma shortE_down q n T : (2<=q+n)%nat -> shortE q n T=shortE (S q) n T.
Proof.
 intro H. pose proof (token_down q n T H) as K. unfold shortToken in K. lia.
Qed.
Theorem shortE_strip P n T j : (n<=P)%nat -> (j<=P)%nat -> (2<=P)%nat -> shortE (P-j+(P-n)) n T=shortE (P+(P-n)) n T.
Proof.
 intros N J P2. induction j as [|j IH];[rewrite Nat.sub_0_r;reflexivity|]. rewrite <-IH by lia. rewrite shortE_down by lia. f_equal. lia.
Qed.
(* the lowered price is in the band of rung 0 *)
Lemma lowered_band P j x : (j<P)%nat -> x mod 4=3 -> onStrip P j x ->
 let y:=lowered P j x in y mod 4=3 /\ 352*scale P<15*chargeAt P y /\ switchBand P y /\ 3*x=3*y+2*scale (S P)-2*scale (S P-j).
Proof.
 intros J M (Lo & Hi) y. pose proof (lowered_seed P j x) as E. fold y in E. pose proof (raise_closed j P ltac:(lia)) as R.
 rewrite (raise_last j P ltac:(lia)),Z.add_assoc,<-E in Hi. rewrite <-E in Lo.
 pose proof (scale_mono (S (P-j)) (S P) ltac:(lia)) as Mn. rewrite (scaleS P) in Mn. unfold switchBand,lowStart in *.
 assert (R4:4*(x-y)=raise P j).
 { unfold chargeAt in E. lia. }
 assert (Md:raise P j mod 16=0).
 { assert (Q:exists c,scale (S P)=16*c /\ exists e,scale (S P-j)=16*e).
   { destruct (scale_div 2 (S P) ltac:(lia)) as [c C]. destruct (scale_div 2 (S P-j) ltac:(lia)) as [e W]. change (scale 2) with 16 in C,W. exists c. split;[lia|]. exists e. lia. }
   destruct Q as (c & C & e & W). rewrite C,W in R. pose proof (Z.div_mod (raise P j) 16 ltac:(lia)). pose proof (Z.mod_pos_bound (raise P j) 16 ltac:(lia)). lia. }
 split;[pose proof (Z.div_mod (raise P j) 16 ltac:(lia));lia|]. split;[lia|]. split;[lia|]. lia.
Qed.
Lemma lowered_stop P j x n T ws q v : (1<=P)%nat -> (j<P)%nat -> x mod 4=3 -> onStrip P j x -> fallsTo P j x ws q n T v -> (P<=2*n+3)%nat ->
 stopAt P n T.
Proof.
 intros P1 J M On (_ & _ & _ & N & _ & Ng & Sk) Nl. destruct (lowered_band P j x J M On) as (_ & Lo & Hi & _). set (y:=lowered P j x) in *.
 assert (M4:lowStart P y mod 4=0) by (exact (lin3xu9_visit.low_mod P y P1)).
 pose proof (seek_edge P (lowStart P y) (KR P-3*y+6) M4) as Se. unfold priceSeek in Sk. destruct (seek P (lowStart P y) (KR P-3*y+6)) as [[u Y] w]. cbn [fst] in Sk. injection Sk as En Et. subst u Y.
 unfold marginSize in Ng. split;[(clear - N;lia)|]. split;[exact Nl|]. split;[(clear - M4 N Ng Se y; lia)|].
 destruct Se as [[(E1 & E2)|B] _].
 - subst n. rewrite E2. unfold switchBand in Hi. unfold lowStart. lia.
 - rewrite scaleS in B. lia.
Qed.
Theorem rung_token P j x n T ws q v : RegSz P -> lin3e39_sz.ChSz P -> (P mod 4=0)%nat -> (j<P)%nat -> 0<=lowered P j x -> x mod 4=3 -> onStrip P j x ->
 fallsTo P j x ws q n T v -> (P<=2*n+3)%nat ->
 (rN (Z.to_N (shortToken q n T-2))=0%nat /\ p4 P<=Z.of_N (Z.to_N (shortToken q n T-2))<=64*p4 (Pnx P)) /\
 0<=shortCost (P+(P-n)) n T<=274*(scale P*scale P) /\ shortCost (P+(P-n)) n T mod 4=0.
Proof.
 intros R Ch M4 J Y0 X3 On F Nl. pose proof (proj1 R) as Big. pose proof (lowered_stop P j x n T ws q v ltac:(lia) J X3 On F Nl) as St.
 destruct (lowered_band P j x J X3 On) as (Y3 & Lo & Hi & _). destruct F as (_ & _ & _ & N & Q & _ & Sk). set (y:=lowered P j x) in *.
 destruct (priceSeek P y) as [[u Y] w] eqn:E. cbn [fst] in Sk. injection Sk as <- <-.
 destruct (back_marks P y n T w R Ch M4 Y3 Y0 Lo Hi E St) as ((_ & Mk) & Cb & C4 & _).
 replace q with (P-j+(P-n))%nat by lia. rewrite (token_strip P n T j ltac:((clear - N; lia)) ltac:((clear - J; lia)) ltac:((clear - Big; lia))). exact (conj Mk (conj Cb C4)).
Qed.
(* the room behind the word of size p *)
Definition roomAt P p (g1:N) (r:nat) : Prop := (bnE p<=g1)%N /\ rN (g1-bnE p)=r /\ p4 P<=Z.of_N (g1-bnE p)<=64*p4 (Pnx P).
Definition restRung (g:N) q n T : N := Z.to_N (Z.of_N g-4-shortCost q n T).
Theorem rung_rest P j n T g r : (2<=P)%nat -> (j<P)%nat -> (1<=n<=P)%nat -> (r<4)%nat -> Z.of_N g<=64*p4 (Pnx P) -> 0<=shortCost (P+(P-n)) n T ->
 roomAt P (2*P+2) (restRung g (P+(P-n)) n T) r -> roomAt P (2*P+2-j) (restRung g (P-j+(P-n)) n T) r.
Proof.
 intros P2 J N R4 Up C0 (A & B & C). unfold restRung in *.
 destruct (lin3xu9_price.cost_sum (P+(P-n)) n T ltac:(lia)) as (_ & (E0 & E0u) & _ & S0). replace (P+(P-n)+n+2)%nat with (2*P+2)%nat in S0 by lia.
 destruct (lin3xu9_price.cost_sum (P-j+(P-n)) n T ltac:(lia)) as (_ & (E1 & E2) & _ & S1). replace (P-j+(P-n)+n+2)%nat with (2*P+2-j)%nat in S1,E2 by lia.
 rewrite (shortE_strip P n T j ltac:(lia) ltac:(lia) P2) in *.
 pose proof (label_mono (2*P+2-j) (2*P+2) ltac:(lia)) as Lm.
 set (c0:=shortCost (P+(P-n)) n T) in *. set (c1:=shortCost (P-j+(P-n)) n T) in *. set (e:=shortE (P+(P-n)) n T) in *.
 set (l0:=Z.of_N (LpN (2*P+2))) in *. set (l1:=Z.of_N (LpN (2*P+2-j))) in *. pose proof (N2Z.is_nonneg (LpN (2*P+2-j))) as Ln. fold l1 in Ln.
 assert (P0:0<p4 P) by (rewrite lin3e93_sweep.p4_eq;apply Z.pow_pos_nonneg;lia).
 apply N2Z.inj_le in A.
 assert (G0:Z.of_N (Z.to_N (Z.of_N g-4-c0))=Z.of_N g-4-c0) by (clear - C P0;lia). rewrite N2Z.inj_sub in C by lia. rewrite G0 in *.
 assert (G1:Z.of_N g-4-c1-Z.of_N (bnE (2*P+2-j))=Z.of_N g-4-c0-Z.of_N (bnE (2*P+2))+8*(l0-l1)) by lia.
 assert (H1:Z.of_N (Z.to_N (Z.of_N g-4-c1))=Z.of_N g-4-c1) by lia.
 assert (A1:(bnE (2*P+2-j)<=Z.to_N (Z.of_N g-4-c1))%N) by (apply N2Z.inj_le;rewrite H1;(clear - A C G0 H1 J Lm P0 P2 S0 S1 c0 c1 e l0 l1;lia)).
 split;[exact A1|]. rewrite (N2Z.inj_sub _ _ A1),H1,G1.
 assert (Le0:(bnE (2*P+2)<=Z.to_N (Z.of_N g-4-c0))%N) by (apply N2Z.inj_le;lia).
 split.
 - apply (rN_of _ r R4). apply (rN_of _ r R4) in B. rewrite (N2Z.inj_sub _ _ Le0),G0 in B. rewrite (N2Z.inj_sub _ _ A1),H1,G1,<-B.
   replace (8*(l0-l1)) with (2*(l0-l1)*4) by ring. apply Z.mod_add. lia.
 - pose proof (N2Z.is_nonneg (bnE (2*P+2-j))) as Bn. pose proof (LpN_lin (2*P+2-j)) as Ll. fold l1 in Ll.
   assert (0<=e+8*l1+8) by (clear - C0 E0u J Ll N P2 c0 e l1;lia). clear - A1 Bn C C0 E0u G0 H H1 J Ll Lm N P2 S0 S1 Up c0 c1 e l0 l1;lia.
Qed.
End lin3xv7_num.

Module lin3xv7_read.
Import lin3e93_sweep lin3e20_zone.
Local Open Scope nat_scope.
Local Opaque p4.
Definition markFit P (g:N) : Prop := (p4 (P/2)<=Z.of_N g<=64*p4 (Pnx P))%Z.
Lemma half_le P : (p4 (P/2)<=p4 P)%Z.
Proof. apply lin3x11_debris.p4_mono. apply Nat.Div0.div_le_upper_bound. lia. Qed.
End lin3xv7_read.

Module lin3xw8b_num.
(* The register cost is bounded by thinF. For either side the
   exceptional set consists of a small gap, near equality to need,
   or a small neighborhood of a boundary of the chosen rung. *)
Import lin3b1_jump lin3s7_blk lin3e93_sweep lin3e105_skel lin3v07_zero lin3e20_zone lin3xw8_pick.
Local Notation BQ := lin3e111_marg.BQ.
Local Opaque p4.
Definition thinF P : Z := 2048*(Z.of_nat (lin3e714_train.limit P)+2)^4.
Definition lowW (w:nat) : Z := 16*(Z.of_nat w*Z.of_nat w)+32*Z.of_nat w+28.
Lemma cost_F P q : (q<=lin3e714_train.limit P)%nat -> BQ q<=thinF P.
Proof.
 intro H. pose proof (lin3e123_tg.BQ_poly q) as B. unfold thinF.
 assert (M:(Z.of_nat q+2)^4<=(Z.of_nat (lin3e714_train.limit P)+2)^4) by (apply Z.pow_le_mono_l;lia). lia.
Qed.
Lemma F_half P : (512<=P)%nat -> 1000*thinF P<=p4 (P/2).
Proof.
 intro L. pose proof (Nat.div_mod P 2 ltac:(lia)). pose proof (Nat.mod_upper_bound P 2 ltac:(lia)).
 pose proof (lin3e707_cost.poly_cost (P/2) P (lin3e714_train.limit P) ltac:(lia) ltac:(lia) (le_n _)).
 unfold thinF. lia.
Qed.
(* the floor of the small register at any level of the ladder is below the cost of the main register *)
Lemma low_F P w : (w<=2*P+2)%nat -> 1000<=thinF P /\ lowW w<=thinF P.
Proof.
 intro H. unfold thinF,lowW,lin3e714_train.limit. rewrite Nat.pow_2_r,Nat2Z.inj_mul. set (u:=Z.of_nat (4*P+16)*Z.of_nat (4*P+16)+2).
 assert (U:2<=u /\ Z.of_nat w*Z.of_nat w+Z.of_nat w<=u) by (unfold u;nia).
 lia.
Qed.
Lemma polyL_low w : Z.of_nat (lin3w58_life.polyL w+12*w)=2*lowW w.
Proof. unfold lowW,lin3w58_life.polyL,lin3e93_frz.mf. nia. Qed.
Definition midW w (e:Z) : Prop := 3*Z.of_N (LpN w)-12<e<3*Z.of_N (LpN w)+5*Z.of_nat w.
(* A ladder of any top rung n = S m <= 2P + 2 and any need N of the word: e = g1 + 8 LpN w - N. thinL is its thin set; pickL : thinL, or room, or a rung
   takes the rest. Instances: KE (n = 2P + 2, N = needR: thin7, pick7) and K1 (n = 2P + 1, N = needG: lin3xz6_num.thinG, pickG). *)
Section Ladder.
Variables (P n m:nat) (B0:Z) (g1:N).
Definition eL w : Z := Z.of_N g1+8*Z.of_N (LpN w)-B0.
Definition thinL : Prop :=
 let d:=B0-Z.of_N g1 in
 Z.of_N g1<thinF P \/ (-thinF P<d<2*thinF P) \/
 exists w,thinF P<=6*Z.of_N (LpN w) /\ (w<=n)%nat /\ eL w<=6*Z.of_N (LpN w)-11 /\
  (((w<=m)%nat /\ -13<eL w<lowW w) \/ midW w (eL w)).
Hypotheses (Hm:n=S m) (Hu:(n<=2*P+2)%nat) (Nd:B0=8*Z.of_N (LpN n)-6*Z.of_nat P-4).
(* The top and the amount needed determine the whole ladder.
   A residue is needed only when the original word fits directly. *)
Theorem pickL (need:N) : B0=Z.of_N need ->
  (0<Z.of_N g1 -> (Z.of_N g1-B0) mod 4=1) -> Z.of_N g1<=64*p4 (Pnx P) ->
  thinL \/
  ((need<=g1)%N /\ rN (g1-need)=1%nat /\ thinF P<=Z.of_N (g1-need)<=64*p4 (Pnx P)) \/
  exists w, thinF P<=6*Z.of_N (LpN w) /\ lin3xs8_ladfold.onRung n w g1 need /\
    (w=n -> thinF P<=Z.of_N (g1+8*LpN w-need)).
Proof.
  intros HN Res Up. destruct (low_F P 0 ltac:(lia)) as (K & _).
  destruct (Z_lt_ge_dec (Z.of_N g1) (thinF P)) as [G|G]; [left; left;exact G|].
  destruct (Z_le_gt_dec (B0-Z.of_N g1) (-thinF P)) as [D|D].
  { right. left. split; [lia|]. split; [|lia].
    apply (lin3xu3_num.rN_of _ 1 ltac:(lia)). rewrite N2Z.inj_sub by lia.
    rewrite <-HN. apply Res. lia. }
  destruct (Z_lt_ge_dec (B0-Z.of_N g1) (2*thinF P)) as [D1|D1]; [left; right; left;lia|].
  (* Shifting the tiled intervals by ten makes e exactly range from
     -12 to 6 Lp(w)-11. A deficit of at least twice the budget
     guarantees enough room at this rung without a second search. *)
  destruct (lin3xs8_ladder.rung_interval (B0-Z.of_N g1-10) 0 n
    ltac:(change (Z.of_N (LpN 0)) with 1;lia) ltac:(rewrite Nat.add_0_l;lia))
    as (w & W & I).
  rewrite Nat.add_0_l in W.
  assert (W2:(2<=w)%nat).
  { destruct w as [|[|w]];[change (Z.of_N (LpN 0)) with 1 in I|change (Z.of_N (LpN 1)) with 5 in I|];lia. }
  assert (E:-13<eL w<=6*Z.of_N (LpN w)-11) by (unfold eL;lia).
  assert (Top:w=n -> thinF P<=eL w) by (intro Eq;unfold eL;rewrite Eq;lia).
  assert (Choice:(((w<=m)%nat /\ -13<eL w<lowW w) \/ midW w (eL w)) \/
                 (lowW w<=eL w /\ ~midW w (eL w))).
  { pose proof (low_F P w ltac:(lia)). unfold midW. lia. }
  destruct Choice as [Bad|(Low & Mid)].
  - left. right. right. exists w. split;[lia|]. split;[lia|]. split;[lia|exact Bad].
  - right. right. exists w. split;[lia|]. split;[|intro Eq;specialize (Top Eq);unfold eL in Top;lia].
    pose proof (polyL_low w). pose proof (LpN_eq w).
    unfold midW,eL in *. unfold lin3xs8_ladfold.onRung,lin3w58_desc.bandR. lia.
Qed.
End Ladder.
Definition thin7 P := thinL P (2*P+2) (2*P+1) (needR P).
(* Once the fee is outside the exceptional set, the short word either
   fits and leaves digit one, or descends to a rung with enough room. *)
Definition room_side b P p (g:N) r : Prop :=
  let n:=lin3xw2_room.needB b p in
  (n<=g)%N /\ rN (g-n)=r /\ thinF P<=Z.of_N (g-n)<=64*p4 (Pnx P).
Definition readyB b P (g:N) : Prop :=
  let p:=(2*P+2)%nat in
  room_side b P p g 1%nat \/
  exists w, thinF P<=6*Z.of_N (LpN w) /\ lin3xw2_room.holdsB b p w g /\
    (w=lin3xw2_room.topB b p -> thinF P<=Z.of_N (g+8*LpN w-lin3xw2_room.needB b p)).
Theorem pick7 P g1 : needR P=8*Z.of_N (LpN (2*P+2))-6*Z.of_nat P-4 ->
 ((0<Z.of_N g1)%Z -> (Z.of_N g1-needR P) mod 4=1) -> Z.of_N g1<=64*p4 (Pnx P) ->
 thin7 P g1 \/ readyB false P g1.
Proof.
 intros Nd Res Up.
 exact (pickL P (2*P+2) (2*P+1) (needR P) g1 ltac:(lia) ltac:(lia)
   Nd (bnE (2*P+2)) eq_refl Res Up).
Qed.
End lin3xw8b_num.

Module lin3f80_f55_rows.
(* Every positive run of turns accepts either head. The saved prefix
   contributes exactly as much as the rewind consumes, except for the
   first marker at FV. Only a 0 head entering at F1 adds a further cell. *)
Import Arith List ZArith NArith Lia Individual62 lin3b2_rle lin3e20_zone lin3e41_tow lin3e331_unit lin3e716_iter lin3e725_tag lin3e766_roll
 lin3e714_train lin3f10_guard lin3f27_link lin3f80_f26_generic lin3f79_base lin3xu3_core.
Local Open Scope nat_scope.
Definition head (c:bool) := if c then 1 else 0.
Definition extra (c:bool) fr := if c then 0 else match fr with F1=>1 | _=>0 end.

Theorem pass_front c mg d r u h m fr q s :
 let P:=dP d in let n:=savedCount d r u h (m-u) in
 rOK mg -> lin3h97_row.rowOK d r u -> u<m -> rowGuards d r u h (m-u) ->
 pricesFit d r m n -> (0<n \/ fr<>FV) -> 64<=q -> q+(m-u)*(P+3)+h+2<=limit P ->
 at0 (head c) mg P fr q s ->
 exists o l e y,StepOKL s o l e /\ frontX (head c) mg P y e /\
   q+(m-u)*(P+3)+h<=y+1 /\ y<=q+(m-u)*(P+3)+h+extra c fr /\
   forall B,den (afterPasses d r u h m B) 0inf=o (den B 0inf).
Proof.
 intros P n R (L & Ln & Hp & Hm & He) Um Gd (Len & Tg) Pos Q Lim H.
 pose proof (Nat.le_0_l ((m-u)*(P+3))).
 pose proof (guards_le _ _ _ _ _ Gd) as Le. fold n in Le.
 destruct (gaps_head (head c) mg P fr _ q s (proj1 R) L Tg Q ltac:(rewrite Len;lia) H)
   as (a & Prefix & A).
 rewrite Len in A. pose proof (gapAdj_le fr n) as Adj.
 set (f:=match fr with F1=>true | _=>false end).
 assert (M:regC c mg P f (q+n-gapAdj fr n) 3 a).
 { unfold f. destruct n,fr,c;try exact A;destruct Pos;(lia || contradiction). }
 destruct (row_rewind c mg (proj1 R) d r u L Ln Hp Hm He u h (m-u) (le_n _) Gd
   f (q+n-gapAdj fr n) 3 a ltac:(lia) ltac:(fold P n;unfold extraC;destruct c,f;lia) M)
   as (o & l & e & y & Run & End & Y & D).
 fold P n in End,Y. assert (Et:m-u=S (m-u-1)) by lia.
 do 2 eexists. exists e,y.
 split;[exact (StepOKL_trans _ _ _ _ _ _ _ (vtrainC_okL _ _ _ Prefix) Run)|].
 split.
 { rewrite Et in End. unfold endC in End.
   match type of End with context [if ?b then _ else _] => destruct b end;[right|left];destruct c;exact End. }
 rewrite Et in Y at 2. unfold extraC,f,extra in *.
 split;[destruct c,fr;lia|]. split;[destruct c,fr;lia|].
 intro B. unfold afterPasses. rewrite trailRuns_den,markers,D. reflexivity.
Qed.
End lin3f80_f55_rows.

Module lin3xv4_link.
(* A stack reads its free suffix through either head. *)
(* The whole stack preserves the incoming width. When the first
   row receives the extra visit it contributes at least P+2. *)
Import Individual62 lin3r_rules lin3b2_rle lin3e716_iter lin3f27_fold lin3e714_train lin3i42_link lin3i03_meter lin3i44_tape lin3e93_sweep lin3f80_f55_rows
 lin3xu3_core.
Local Open Scope nat_scope.
Definition stackRead P c (b:bool) n g f out (B:list run->list run) : Prop :=
 forall mg q s,(1<=mg)%Z ->
 Z.to_nat (mg+Z.of_nat n-536870912)+(liftP n P+37)<=q ->
 q+g+4<=limit P -> at0 (head c) mg P f q s ->
 exists o l e y,StepM s o l e /\
   at0 (head c) (mg+Z.of_nat n) (liftP n P) out y e /\
   q+(match n with 0=>0 | S _=>if b then P+2 else 0 end)<=y<=q+g /\
   forall T,den (B T) 0inf=o (den T 0inf).

(* Only the root can lose a cell. *)
Theorem sweep q gain g X {M m F d r u h t Br B mid P f out gr n b} :
 stackRead P true b n gr f out B ->
 metAt M m F (den (rearAfter d r u h t (Br (B X)))) mid ->
 Z.to_nat (10+Z.of_nat n-536870912)+(liftP n P+38)<=q ->
 q+g+gr+4<=limit P ->
 (forall s,F s -> exists o l e y,StepM s o l e /\ stateG 10 P (f,3) y e /\
   q<=y+1 /\ y<=q+g /\ q+gain<=y+1 /\
   forall T,den (rearAfter d r u h t (Br T)) 0inf=o (den T 0inf)) ->
 exists dst z,mid -[tm]->* dst /\ z<=q+g+gr /\ q+gain<=z+1 /\
   atGM M m (10+Z.of_nat n) (liftP n P) (out,3) z X dst.
Proof.
 intros Rows At Lo Hi Root.
 set (Qe:=fun e:sst=>exists z,z<=q+g+gr /\ q+gain<=z+1 /\
   stateG (10+Z.of_nat n) (liftP n P) (out,3) z e).
 assert (St:forall s,F s -> exists o l e,StepM s o l e /\ Qe e /\
   den (rearAfter d r u h t (Br (B X))) 0inf=o (den X 0inf)).
 { intros s Fs. destruct (Root s Fs) as (o1 & l1 & e1 & y & R1 & M1 & A & H & G & D1).
   destruct (Rows 10%Z y e1 ltac:(lia) ltac:(lia) ltac:(lia) M1)
     as (o2 & l2 & e2 & z & R2 & M2 & Width & D2).
   do 2 eexists. exists e2. split;[exact (StepM_trans _ _ _ _ _ _ _ R1 R2)|]. split.
   - exists z. split;[lia|]. split;[lia|exact M2].
   - cbv beta. rewrite D1,D2. reflexivity. }
 destruct (met_step _ _ _ Qe _ (den X) mid St At) as (dst & Run & e & W & G & t0 & (z & U & L & E) & Rest).
 exists dst,z. split;[exact Run|]. split;[exact U|]. split;[exact L|]. exists e,W,G,t0. exact (conj E Rest).
Qed.
Definition leanFront (x:nat) : lin3f27_link.front := match x mod 4 with 1 | 2 => lin3f27_link.FV | _ => lin3f27_link.F1 end.
End lin3xv4_link.

Module lin3xv9_deep.
(* The cascade below the limit 512 X.  When 15 A > 512 X no strip holds the register: after any number of drops it falls as a whole train of its own size (lin3xu9_cast.placeH, lin3xu2_core.fellAll).
   deep_marks : every marker of the visit, the size and the place of the train. *)
Import lin3e772_index lin3e775_seed lin3xu2_fall lin3xu2_core lin3r_rules lin3t_round lin3b1_jump lin3e9_unit lin3e35_kap lin3e35_cst lin3e38_sz
 lin3e774_residue lin3e774_clock lin3e774_land lin3e775_drop lin3e775_base lin3xu2_seed lin3xu2_seek lin3xu9_res lin3xu9_cast lin3xu9_mark lin3xu9_visit.
Local Notation scale := lin3e774_residue.scale.
Local Opaque KR.
Theorem deep_marks P h x a b G i lo hi :
 (2<=h)%nat -> (h+S i<P)%nat -> fam good P h x -> highSlot P x a b G -> 512*scale P<15*chargeAt P x ->
 lo<=6*Z.of_N (LpN (P-S i))+2 -> lo<=KR P-3*x+6<=hi -> 6*Z.of_N (LpN P)+2+3*scale P<=hi ->
 let '(ws,(q,n,T,v)):=cascadeH P i x in
 fallsTo P (S i) x (sixLabel P::ws) q n T v /\ halted P h (lowStart P x+raise P (S i)) (P-S i) n T v /\ edge P n T /\ Forall (fun m=>lo<=m<=hi) (ws++[v]).
Proof.
 intros H2 J W Slot Hi0 Lo Lv Hi. pose proof (raise_nonneg i (P-1)) as Rn.
 assert (Top:15*(lowStart P x+raise P (S i))<8*scale P).
 { pose proof (raise_closed (S i) P ltac:(lia)) as A. pose proof (scale_pos (S P-S i)). rewrite scaleS in A. unfold lowStart. lia. }
 pose proof (cascadeH_runG good res_good P h x i a b G H2 W J Top Slot) as Run.
 destruct Slot as (G6 & Ha & Ng & E & U). pose proof Top as Top1. cbn [raise] in Top1.
 set (s:=lowStart P x+2*scale (S P)) in *.
 assert (Rs:reseed P h x s) by (apply reseed_add;[apply reseed_start|lia]).
 pose proof (W _ Rs) as Sd.
 assert (Tr:track P s 0 P s) by (apply track_first;lia).
 pose proof (far_enough _ _ _ _ _ _ (proj1 Sd) (proj1 Tr) ltac:(lia) Ng) as N0'.
 pose proof (proj1 (proj1 Sd)) as Size.
 pose proof (reserve_big P (P-1) s ltac:(lia) N0') as Rv.
 assert (St:halted P h s (P-1) P s (KR P-3*x+6)).
 { unfold halted. replace (P-P)%nat with 0%nat by lia. rewrite Nat.add_0_r.
   split;[lia|]. split;[exact Tr|]. split;[exact N0'|]. split;[rewrite <-U;unfold label;lia|]. split;[exact Rv|]. apply child_shift;lia. }
 assert (Ed:edge P P s) by (split;[left;reflexivity|apply mod4_add;[exact (low_mod P x ltac:(lia))|apply scale_mod;lia]]).
 pose proof (later_marks good res_good P h lo hi H2 Hi i (P-1) _ P s (KR P-3*x+6) (fam_all good P h x _ W Rs) ltac:(clear - H2 J Size;lia) St ltac:(unfold s;(clear - Top1;lia)) Ed
   ltac:(replace (P-1-i)%nat with (P-S i)%nat by (clear - H2 J Size;lia);exact Lo) Lv) as M.
 unfold cascadeH in *. fold s in Run |- *. rewrite (seek_neg P s _ Ng) in *.
 destruct (later i (P-1+(P-P)) P s (KR P-3*x+6)) as [ws [[[q n] T] v]].
 destruct Run as (St2 & _ & F & _). destruct M as (M1 & M2 & M3).
 split;[exact F|]. split;[exact St2|]. split;[exact M3|]. apply Forall_app. split;[exact M1|constructor;[exact M2|constructor]].
Qed.
End lin3xv9_deep.
