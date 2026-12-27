(* 9 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_r6_sym c0_to_c0_closure c3_to_d28_climb e12_to_e17_bval e17_to_e19_step e17_to_f74_low e22_aend_to_aend
 e267_to_e581_range e269_to_e581_low e26_to_e485_digits e27_to_e28_merge e27_to_xv8_fall e30_to_e40_chk e343_to_e695_law e38_to_e579_speed
 e38_to_e772_index e39_to_w08_pow e774_to_e775_short.
From L3 Require lin3e774_tail.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e774_path.
Import lin3b1_jump lin3d25_train lin3s7_blk lin3e15_psi lin3e17_abs lin3e17_val lin3e774_residue lin3e774_clock lin3e774_switch lin3e774_land
 lin3e774_tail lin3e35_hcr.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma absorb_one h M n w G Z :
 (2<=M)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 Land M (aim w G) Z ->
 through h (S M) n Z (6*LpN n-4)%N ->
 through h M (S n) w G.
Proof.
 intros Big K L I H Landed (u & W & Nu & Form & F & Len & Idx & Val & Walk).
 destruct (Land_props _ _ _ Big Landed) as (_ & _ & _ & V).
 exists u,W. split;[exact Nu|]. split;[exact Form|]. split;[exact F|].
 split;[lia|]. split;[exact Idx|].
 cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq. split.
 - cbn [absT]. rewrite Val. f_equal. unfold aim in V. rewrite (scaleS (S M)). lia.
 - intros l c rr. pose proof (LpN_pos n).
   destruct (mark M true w Z G (N.to_nat (6*LpN n)) l c (trainR (map N.to_nat (dtsN n)) rr)
       K L Big I H ltac:(lia) Landed) as (v & Price & Step).
   destruct (Walk l v rr) as (b & Cost & Run).
   exists b. split;[cbn [absQ];lia|].
   replace (N.to_nat (6*LpN n)-4)%nat with (N.to_nat (6*LpN n-4)) in Step by lia.
   cbn [map trainR]. exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Step) Run).
Qed.
Theorem run_clock p h x :
 good p h x ->
 forall n t M w G, clock p x t n (aim w G) -> M=(S p+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 -2*scale (S n)<=aim w G -> through h M n w G.
Proof.
 intros Good. pose proof (proj1 (proj1 Good)) as Size.
 induction n as [|n IH];intros t M w G C E L K Len I H B.
 - pose proof (proj1 (proj1 (proj2 (proj2 Good))));lia.
 - destruct (Z_lt_ge_dec (aim w G) 0) as [Neg|Pos].
   + exact (switch_tail _ _ _ _ _ _ _ _ Good C E L K Len I H (conj B Neg)).
   + assert (A:0<=aim w G) by lia.
     destruct (land_before _ _ _ _ _ _ _ Good C E A) as [Z Hit].
     assert (Big:(2<=M)%nat) by lia.
     destruct (Land_props _ _ _ Big Hit) as (Ok & Lz & Iz & V).
     pose proof (clock_left _ _ _ _ _ _ (proj1 Good) C A) as Left.
     assert (G6:(10<=6*LpN n)%N).
     { destruct n;[lia|]. rewrite LpN_S. pose proof (LpN_pos n). lia. }
     assert (Y:aim Z (6*LpN n-4)=4*aim w G-2*scale (S n)).
     { unfold aim in *. unfold scale. pose proof (pow4_L n). lia. }
     apply (absorb_one h M n w G Z Big K Len I H Hit).
     refine (IH (S t) (S M) Z (6*LpN n-4)%N _ ltac:(lia) ltac:(lia) Ok Lz Iz ltac:(lia) ltac:(lia)). rewrite Y. exact (next_clock _ _ _ _ _ C).
Qed.
End lin3e774_path.

Module lin3e774_third.
Import lin3e19_can lin3e28_merge lin3e774_residue lin3e774_clock lin3e772_res lin3e774_ready lin3e774_land lin3e40_w4 lin3e38_lvl lin3e772_index
 lin3e9_inv.
Local Open Scope N_scope. Local Open Scope Z_scope.
Lemma from_window P h A T :
 let M:=scale (S (S h)) in
 mwin false P h h (Z.to_N (A mod M))=true ->
 0<=T -> (exists z,T= -A+z*M) -> ready P h (Z.to_N T).
Proof.
 intros M W H [z E]. pose proof (scale_pos (S (S h))) as L. fold M in L.
 pose proof (proj2 (window_sign _ _ _ _ _ W)) as B. fold (scale (S (S h))) in B;fold M in B.
 pose proof (Z.mod_pos_bound A M L) as D.
 refine (first_ready P h _ _ _ _ W).
 - apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact (proj2 D).
 - apply N2Z.inj. rewrite N2Z.inj_mod by (pose proof (p4_pos (S (S h)));lia).
   rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite Z2N.id,p4_NZ by lia;fold (scale (S (S h)));fold M;lia).
   rewrite !p4_NZ,!Z2N.id by lia. fold (scale (S (S h)));fold M. rewrite E,Z.mod_add by lia.
   apply Z.mod_opp_l_nz;lia.
Qed.
Theorem third_good k x :
 let P:=PL k 3 in let h:=(k+9)%nat in
 (3<=k)%nat -> x mod mZ h=c4h k -> middle P x ->
 good P h (startT P x).
Proof.
 intros P h K R [Lo Hi].
 pose proof (P4_ka k K) as J. fold P in J.
 assert (Size:(3*h+4<=P)%nat) by (unfold h;lia).
 pose proof (third_digit k x K R) as E.
 assert (D:digits P h (startT P x)) by exact (conj Size E).
 assert (A:clock P (startT P x) 0 P (startT P x)) by (apply first_clock;unfold startT;lia).
 assert (X:0<=startT P x).
 { destruct (Z_le_gt_dec 0 (startT P x));[lia|].
   pose proof (far_enough _ _ _ _ _ _ D A ltac:(lia) ltac:(lia)).
   unfold startT,marginSize in *. clear - H Hi J K P h;lia. }
 split;[exact D|]. split;[exact X|].
 set (M:=scale (S (S h))). set (a:=chargeAt P (c4h k)).
 assert (W:mwin false P h h (Z.to_N (a mod M))=true) by exact (mwin4_K k K).
 destruct (scale_div (S (S h)) P ltac:(clear - J K M P Size a h;lia)) as [v V]. fold M in V.
 assert (F:startT P x= -a+(8*v-x/mZ h)*M).
 { pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);(clear - H h;lia))) as U.
   rewrite R in U. unfold startT,a,chargeAt. rewrite V.
   assert (M4:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
   rewrite M4. clear - J K M M4 P R U a h;nia. }
 split.
 - exact (from_window P h a _ W X (ex_intro _ _ F)).
 - apply (from_window P h a _ W);[pose proof (scale_pos (S (S P)));(clear - F H M P X a h;lia)|].
   exists (8*v-x/mZ h+16*v). rewrite F,(scaleS (S P)),(scaleS P),V. fold M. ring.
Qed.
End lin3e774_third.

Module lin3e775_base.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_val
 lin3e27_merge lin3e28_merge lin3e774_switch lin3e775_drop.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Definition lowAim q a G := Z.of_N (bOf (S q) a)+Cw (S q) false-Z.of_N (G-2).
Definition label (a b:N) := 6+3*Z.of_N a+Z.of_N b.
Lemma low_word q w : okG w -> length w=S q -> (1<=idx w)%N ->
 let a:=(idx w+1)%N in
 (2<=a<=LpN (S q))%N /\
 enc (phiO (S q) (N.to_nat a))=reg false w /\
 Ev w=Z.of_N (bOf (S q) a)+Cw (S q) false.
Proof.
 intros K L I a. destruct (okG_blk w K) as (_ & B & E). rewrite L in B,E.
 assert (D:(2<=a<=LpN (S q))%N) by (unfold a;lia).
 split;[exact D|]. split.
 - pose proof (proj1 (reg_phi _ false _ K L I)) as R.
   rewrite (proj1 (phiFN_O _ _)) in R. exact R.
 - pose proof (entry_Ev (S q) a (Z.of_N (bOf (S q) a)) 0) as F.
   rewrite (proj2 (N.ltb_ge _ _) (proj2 D)) in F. cbv zeta in F.
   replace (a-1)%N with (idx w) in F by (unfold a;lia).
   specialize (F I B ltac:(lia)). rewrite E in F. lia.
Qed.
Lemma low_represent q a G : (2<=a<=LpN (S q))%N ->
 exists w, okG w /\ length w=S q /\ (1<=idx w)%N /\ (idx w+1=a)%N /\
 enc (phiO (S q) (N.to_nat a))=reg false w /\ aim w G=lowAim q a G.
Proof.
 intro H. set (w:=blkN (S q) (a-1)).
 assert (K:okG w) by (apply blk_okG;lia).
 assert (L:length w=S q) by apply blkN_length.
 assert (E:idx w=(a-1)%N) by (apply idx_blkN;lia).
 assert (I:(1<=idx w)%N) by lia.
 destruct (low_word q w K L I) as (_ & Reg & V).
 replace (idx w+1)%N with a in Reg,V by lia.
 exists w. split;[exact K|]. split;[exact L|]. split;[exact I|].
 split;[lia|]. split;[exact Reg|]. unfold aim,lowAim. lia.
Qed.
Lemma descent_gap q a G :
 (1<=q)%nat -> (6<=G)%N ->
 Z.of_N G-Z.of_N (bOf (S q) a)=reserve q (lowAim q a G).
Proof.
 intros H B. unfold reserve,lowAim. rewrite low_correction by lia. lia.
Qed.
Definition pos q a b G n l rr :=
 cfgR l (N.to_nat b) (enc (phiO (S q) (N.to_nat a)))
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN n)) rr).
Definition freshAt q n T v l rr :=
 cfgR (ls l [2%nat;Z.to_nat v]) 2 (reg true (childWord q))
    (tc t1 *> [S0]^^(Z.to_nat (reserve q T)) *> trainR (map N.to_nat (dtsN n)) rr).
Theorem low_descent q a b G n :
 (1<=q)%nat -> (a<=2*LpN (S q))%N -> (6<=G)%N ->
 0<=reserve q (lowAim q a G) ->
 forall l rr,pos q a b G n l rr -[tm]->* freshAt q n (lowAim q a G) (label a b) l rr.
Proof.
 intros H B D U l rr. pose proof (descent_gap q a G H D) as V.
 pose proof (flevel_bOf (S q) a G ltac:(lia) ltac:(lia)) as E.
 pose proof (proj2 (lin3s3_fdesc.flevel_spec (S q) t1 a G _ l (N.to_nat b)
   (trainR (map N.to_nat (dtsN n)) rr) (or_intror eq_refl) ltac:(lia) B E)) as R.
 replace (S q-1)%nat with q in R by lia. rewrite child_entry in R by lia.
 unfold pos,freshAt,label.
 replace (Z.to_nat (6+3*Z.of_N a+Z.of_N b)) with (6+3*N.to_nat a+N.to_nat b)%nat by lia.
 replace (Z.to_nat (reserve q (lowAim q a G))) with (N.to_nat (G-bOf (S q) a)) by lia.
 exact R.
Qed.
End lin3e775_base.

Module lin3e775_mark.
Import lin3r_rules lin3b1_jump lin3d25_train lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e774_residue lin3e774_switch
 lin3e35_hcr lin3e775_base.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Definition nextG n := (6*LpN n-4)%N.
Theorem low_mark q n a b G W :
 let T:=lowAim q a G in
 (1<=q)%nat -> (1<=n)%nat -> (2<=a<=LpN (S q))%N -> (6<=G)%N ->
 Land (S q) T W ->
 exists i j, (2<=i<=LpN (S (S q)))%N /\
 lowAim (S q) i (nextG n)=4*T-2*scale (S n) /\
 label i j=label a b+3*T /\
 forall l rr,pos q a b G (S n) l rr -[tm]->+
             pos (S q) i j (nextG n) n l rr.
Proof.
 intros T Q N0 H D Hit.
 destruct (low_represent q a G H) as (w & K & L & I & E & Reg & V).
 destruct (Land_props (S q) T W ltac:(lia) Hit) as (Ok & LW & IW & Val).
 destruct (low_word (S q) W Ok LW IW) as (Bounds & New & Eq).
 pose proof (LpN_ge5 n N0) as B.
 assert (Run:forall l rr, exists v,
  (N.of_nat v+cellsW W=b+cellsW w+G+4)%N /\
  pos q a b G (S n) l rr -[tm]->+
    pos (S q) (idx W+1) (N.of_nat v) (nextG n) n l rr).
 { intros l rr. fold T in V. rewrite <-V in Hit.
   destruct (mark (S q) false w W G (N.to_nat (6*LpN n)) l (N.to_nat b)
     (trainR (map N.to_nat (dtsN n)) rr) K L ltac:(lia) I D ltac:(lia) Hit)
      as (v & C & R).
   exists v. rewrite N2Nat.id in C. split;[exact C|].
   unfold pos,nextG. rewrite Reg,New,Nat2N.id. cbn [dtsN]. rewrite lin3e0_fastphi.LpF_eq.
   replace (N.to_nat (6*LpN n)-4)%nat with (N.to_nat (6*LpN n-4)) in R by lia.
   exact R. }
 destruct (Run 0inf 0inf) as (v & Cost & _).
 exists (idx W+1)%N,(N.of_nat v). split;[exact Bounds|]. split.
 - unfold lowAim at 1. unfold nextG,scale. pose proof (pow4_L n). lia.
 - split.
   + pose proof (idx3 w (okG_fex w K)) as X. pose proof (idx3 W (okG_fex W Ok)) as Y.
     fold T in V. unfold aim in V. unfold label. lia.
   + intros l rr. destruct (Run l rr) as (u & C & R).
     replace v with u by lia. exact R.
Qed.
End lin3e775_mark.

Module lin3e775_clock.
Import lin3r_rules lin3b1_jump lin3e9_unit lin3e774_residue lin3e774_clock lin3e774_switch lin3e774_land lin3e35_cst lin3e775_drop lin3e775_base
 lin3e775_mark.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Fixpoint seek (n:nat) (T v:Z) : nat*Z*Z :=
 match n with
 | O => (O,T,v)
 | S u => if T <? 0 then (n,T,v)
          else seek u (4*T-2*scale n) (v+3*T)
 end.
End lin3e775_clock.

Module lin3e775_fit.
Import lin3e774_residue lin3e772_res lin3e774_land lin3e774_ready lin3e28_merge lin3e775_short.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR.
Lemma narrow_later p h x t n M Y m :
 0<=x -> slope p h (Z.to_N x) -> (t+n=p)%nat -> (1<=t)%nat -> (h<=n)%nat -> (h<M<=S p+t)%nat ->
 8*scale n<=15*Y -> Y<scale (S M) ->
 1<=m -> Y+scale (S (S n))*m=scale t*x+2*scale (S n) ->
 complete h n M (Z.to_N Y).
Proof.
 intros X D E T L U B F I Eq. pose proof (scale_pos n) as Pos.
 assert (H:scale (S M)<=scale (S (S p+t))) by (unfold scale;apply Z.pow_le_mono_r;lia).
 refine (narrow_rest p h _ D (n-h) t n _ M _ ltac:(lia) T (pre_stage p x t n (S p+t) Y m E eq_refl X ltac:(lia) ltac:(lia) I Eq) _ U _).
 - apply N2Z.inj_le. rewrite !N2Z.inj_mul,p4_NZ,Z2N.id by lia. exact B.
 - apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact F.
Qed.
Lemma narrow_first p h x M :
 good p h x -> (h<M<=S p)%nat ->
 8*scale p<=15*x -> x<scale (S M) -> complete h p M (Z.to_N x).
Proof.
 intros Good L Low Hi. pose proof Good as (D & X & R & _).
 pose proof R as (H & Size & _ & Mod & Ok & _).
 destruct p as [|p];[lia|].
 pose proof (scale_pos p).
 assert (B:8*scale p<=15*(4*x-2*scale (S p))) by (rewrite scaleS in Low |- *;lia).
 assert (F:4*x-2*scale (S p)<scale (S (S M))) by (rewrite (scaleS (S M)),(scaleS p);lia).
 assert (C:complete h p (S M) (Z.to_N (4*x-2*scale (S p)))).
 { refine (narrow_later (S p) h x 1 p (S M) _ 1 X (ready_slope _ _ _ R) ltac:(lia) ltac:(lia) ltac:(lia)
     ltac:(lia) B F ltac:(lia) _). rewrite (scaleS (S p)). change (scale 1) with 4. lia. }
 assert (Y:(2*(4^N.of_nat (S p))<=4*Z.to_N x)%N).
 { apply N2Z.inj_le. rewrite !N2Z.inj_mul,p4_NZ,Z2N.id by lia. fold (scale (S p)).
   change (Z.of_N 2) with 2. change (Z.of_N 4) with 4. rewrite (scaleS p) in *;lia. }
 assert (U:(Z.to_N x<(4^N.of_nat (S M)))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact Hi).
 replace (Z.to_N (4*x-2*scale (S p))) with (4*Z.to_N x-2*(4^N.of_nat (S p)))%N in C.
 2:{ apply N2Z.inj. rewrite N2Z.inj_sub by exact Y. rewrite !N2Z.inj_mul,p4_NZ,!Z2N.id by (try rewrite (scaleS p) in *;lia). reflexivity. }
 destruct p;[lia|]. split;[|exact (proj2 C)].
 exact (conj Mod (conj U (conj (short_word _ M _ (proj2 L) Ok) (conj Y (proj1 C))))).
Qed.
End lin3e775_fit.

Module lin3e777_clock.
Import lin3s7_blk lin3e17_abs lin3e28_merge lin3e774_residue lin3e774_clock lin3e772_res lin3e774_ready lin3e774_land lin3e775_short lin3e775_fit.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR.
Definition shiftable p h x r :=
 (2<=h /\ h<r<=S p)%nat /\ digits p h x /\
 (0<=x -> good p h x) /\ good p h (x+scale (S r)).
Lemma land_narrow p h x t n M T :
 digits p h x -> (0<=x -> good p h x) ->
 clock p x t n T -> (2<=M<=S p+t)%nat -> 0<=T<scale (S M) ->
 exists W, Land M T W.
Proof.
 intros Dig Good C Bound [D U].
 assert (X:0<=x).
 { destruct C as [_ [_ R]]. destruct t.
   - change (T=x) in R. lia.
   - destruct R as (m & P & V).
     pose proof (scale_pos (S n)). rewrite (scaleS (S n)) in V.
     destruct (Z_lt_ge_dec x 0);[|lia]. pose proof (scale_pos (S t)). nia. }
 destruct (Good X) as [_ [_ [A _]]].
 pose proof (clock_left p h _ _ _ _ Dig C D) as J.
 destruct C as [P [Def R]].
 set (W:=(S p+t)%nat) in *.
 assert (V:T<scale (S W)).
 { assert (scale (S M)<=scale (S W)) by (unfold scale;apply Z.pow_le_mono_r;lia). lia. }
 assert (F:((Z.to_N T) mod 4=0)%N /\ okW (lowW (Z.to_N T) W)).
 { unfold W. destruct t as [|t].
   - change (T=x) in R. rewrite R,Nat.add_0_r. exact (conj (proj1 (proj2 (proj2 (proj2 A))))
       (proj1 (proj2 (proj2 (proj2 (proj2 A)))))).
   - destruct R as (m & L & Y).
     exact (slope_later p h (S t) n _ (Z.to_N T) _ (ready_slope _ _ _ A) ltac:(lia) ltac:(lia)
       (pre_stage _ _ _ _ _ _ _ P eq_refl X D V L Y)). }
 assert (H:(Z.to_N T<4^N.of_nat (S M))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact U).
 pose proof (landF_gen _ _ (proj1 F) H (short_word W M _ (proj2 Bound) (proj2 F))) as O.
 rewrite Z2N.id in O by lia. eexists. exact (landF_ok M T _ ltac:(lia) O).
Qed.
Lemma lower_narrow p h x r t n M T :
 shiftable p h x r -> clock p x t n T -> M=(r+t)%nat -> (h<=n)%nat ->
 8*scale n<=15*(T+scale (S M)) -> T<0 ->
 0<=T+scale (S M) /\ complete h n M (Z.to_N (T+scale (S M))).
Proof.
 intros [Size [_ [_ Good]]] [P [_ R]] E L B Neg.
 split;[pose proof (scale_pos n);lia|].
 destruct t as [|t].
 - change (T=x) in R. replace n with p in * by lia. replace M with r in * by lia.
   subst T. exact (narrow_first p h _ r Good ltac:(lia) B ltac:(lia)).
 - destruct R as (m & J & V).
   refine (narrow_later p h _ (S t) n M _ m (proj1 (proj2 Good)) (ready_slope _ _ _ (proj1 (proj2 (proj2 Good)))) P ltac:(lia) L ltac:(lia) B ltac:(lia) J _).
   assert (D:scale (S M)=scale (S t)*scale (S r)).
   { rewrite <-scale_add. f_equal. lia. }
   rewrite D. nia.
Qed.
End lin3e777_clock.

Module lin3e777_path.
Import lin3b1_jump lin3s7_blk lin3e15_psi lin3e17_abs lin3e17_val lin3e22_climb lin3e28_merge lin3e774_residue lin3e774_clock lin3e774_switch
 lin3e774_tail lin3e35_hcr lin3e774_path lin3e777_clock.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR.
Theorem switch_short p h x r t n M w G :
 shiftable p h x r -> clock p x t n (aim w G) -> M=(r+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 8*scale n<=15*(aim w G+scale (S M)) -> aim w G<0 -> through h M n w G.
Proof.
 intros Good C E L K Len I H Bnd Neg.
 pose proof (proj1 Good) as Size. pose proof (proj1 (proj2 Good)) as Dig.
 pose proof (far_enough _ _ _ _ _ _ Dig C L Neg) as Gap.
 pose proof (proj1 C) as Tot.
 assert (Room:aim w G<= -(5*Z.of_nat M+8)) by (unfold marginSize in Gap;lia).
 assert (Big:(2<=M)%nat) by lia.
 destruct (switch_run M w G ltac:(lia) K Len I H Room) as (D & U & B & Jump).
 destruct (lower_narrow p h x r t n M _ Good C E L Bnd Neg) as (Pos & CL0 & u & Nu & Form).
 destruct (top_ok M ltac:(lia)) as (Ok & LW & _ & IW).
 set (g:=(G-debit M w)%N) in *. set (W:=topWord M) in *.
 set (Y:=Z.to_N (aim w G+scale (S M))) in *.
 assert (N0:(1<=n)%nat) by lia.
 assert (H6:(6<=g)%N) by (unfold g;lia).
 assert (A:aim W g=Z.of_N Y) by (unfold Y;rewrite Z2N.id by exact Pos;exact U).
 pose proof (absF_CL n M _ W g (Ev W) N0 H6 A CL0) as Run.
 set (Zf:=ZF n M Y) in *.
 assert (EvEq:absT (Ev W) g (dtsN n)=absT (Ev w+scale (S M)) G (dtsN n)).
 { destruct n as [|j];[lia|]. cbn [dtsN absT]. unfold aim in U. f_equal. lia. }
 pose proof (e17_absorb M W g _ _ _ false 0inf 0 0inf Big Ok LW IW Run)
   as (Kf & Lf & If0 & Vf & _).
 rewrite dtsN_length in Lf.
 exists u,Zf. split;[exact Nu|]. split;[exact Form|]. split;[exact Kf|].
 split;[exact Lf|]. split;[exact If0|]. split;[exact (eq_trans Vf EvEq)|].
 intros l c rr.
 destruct (e17_absorb M W g _ _ _ false l (3*N.to_nat (lowering M w)+c)%nat rr Big Ok LW IW Run)
    as (_ & _ & _ & _ & b & Cost & Path).
 exists b. split.
 - destruct n;[lia|]. cbn [dtsN absQ] in Cost |- *. unfold g in Cost. lia.
 - exact (evstep_trans _ _ _ _ (Jump l c _) Path).
Qed.
Theorem run_short p h x r :
 shiftable p h x r ->
 forall n t M w G, clock p x t n (aim w G) -> M=(r+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 8*scale n<=15*(aim w G+scale (S M)) -> aim w G<scale (S M) ->
 through h M n w G.
Proof.
 intros Good. pose proof (proj1 Good) as Size.
 pose proof (proj1 (proj2 Good)) as Dig.
 induction n as [|n IH];intros t M w G C E L K Len I H B U;[lia|].
 destruct (Z_lt_ge_dec (aim w G) 0) as [Neg|Pos].
 - exact (switch_short _ _ _ _ _ _ _ _ _ Good C E L K Len I H B Neg).
 - assert (A:0<=aim w G) by lia.
     destruct (land_narrow p h x t (S n) M _ Dig (proj1 (proj2 (proj2 Good))) C
        ltac:(lia) (conj A U)) as [Z Hit].
     assert (Big:(2<=M)%nat) by lia.
     destruct (Land_props _ _ _ Big Hit) as (Ok & Lz & Iz & V).
     pose proof (clock_left _ _ _ _ _ _ Dig C A) as Left.
     assert (G6:(10<=6*LpN n)%N).
     { destruct n;[lia|]. rewrite LpN_S. pose proof (LpN_pos n). lia. }
     assert (Y:aim Z (6*LpN n-4)=4*aim w G-2*scale (S n)).
     { unfold aim in *. unfold scale. pose proof (pow4_L n). lia. }
     apply (absorb_one h M n w G Z Big K Len I H Hit).
     refine (IH (S t) (S M) Z (6*LpN n-4)%N _ ltac:(lia) ltac:(lia) Ok Lz Iz ltac:(lia) _ _).
     + rewrite Y. exact (next_clock _ _ _ _ _ C).
     + rewrite Y,(scaleS (S M)). rewrite (scaleS n) in B |- *. lia.
     + rewrite Y,(scaleS (S M)). pose proof (scale_pos (S n)). lia.
Qed.
End lin3e777_path.

Module lin3xu8_good.
(* The digits of a train price in every row four and up.  Level k and row a variable.
   trainPrice d x asks, for a price in the middle band, that the start of the train be good (digits + two ready windows).  Rows two and three had it
   (lin3e786_good.second_good, lin3e774_third.third_good); here it is for every generated row profile k z, from the row's window theorems
   (lin3e267_merge.mwin5_K for row four, lin3e270_merge.higher_merge above) and its residue (lin3e267_small.small_merge).
   room_up: the sizes of row i: 3h+4 <= P, 16P+48 <= 4^h, 10P+1 < 4T, 4T+20 < 4^h  (P size, h window, T target), by induction on i. *)
Import lin3e19_can lin3e41_tow lin3e28_merge lin3e774_residue lin3e774_clock lin3e772_res lin3e774_ready lin3e774_land lin3e40_w4 lin3e38_lvl
 lin3e772_index lin3e9_inv.
Local Open Scope Z_scope.
Local Notation span := lin3e270_range.span.
Local Notation target := lin3e267_law.target.
Definition roomUp ka i : Prop :=
 let P:=PL ka (S (S i)) in let h:=span ka i in let T:=target ka i in
 (3*h+4<=P)%nat /\ 16*Z.of_nat P+48<=4^Z.of_nat h /\ 10*Z.of_nat P+1<4*T /\ 4*T+20<4^Z.of_nat h.
Theorem room_up ka i : (3<=ka)%nat -> roomUp ka i.
Proof.
 intro K. unfold roomUp. induction i as [|i IH].
 - pose proof (lin3e40_w3.P3_ka ka K) as U. pose proof (lin3e40_w3.P3_u ka K) as V. pose proof (lin3e35_hcr.lK_Z ka ltac:(lia)) as E.
   unfold span. replace (Z.of_nat (ka+2*0+7)) with (Z.of_nat ka+7) by lia. rewrite Z.pow_add_r by lia. change (4^7) with 16384. cbn [target].
   lia.
 - destruct IH as (A & B & C & D). rewrite (lin3e41_fin.PL_S ka (S (S i))). unfold lin3e20_zone.Pnx.
   replace (span ka (S i)) with (S (S (span ka i))) by (unfold span;lia). cbn [target].
   replace (Z.of_nat (S (S (span ka i)))) with (Z.of_nat (span ka i)+2) by lia. rewrite Z.pow_add_r by lia. change (4^2) with 16.
   split;[lia|]. split;[lia|]. split;lia.
Qed.
Section Row.
Variables (k z:nat).
Hypothesis K : (3<=k)%nat.
Hypothesis Zk : (2*S (span k (lin3e584_row.rowIndex z))<=lin3e35_kap.PbK k)%nat.
Hypothesis Zh : (span k (lin3e584_row.rowIndex z)<=PL k 2)%nat.
Let i := lin3e584_row.rowIndex z.
Let P := PL k (S (S i)).
Let h := span k i.
Let c := lin3e267_law.residue k h i.
Let M := scale (S (S h)).
Lemma window : mwin false P h h (Z.to_N (chargeAt P c mod M))=true.
Proof.
 pose proof (lin3e267_small.small_merge k h i K Zk Zh) as E. cbv zeta in E. change (PL k (S (S i))) with P in E. change (lin3e267_law.residue k h i) with c in E.
 unfold chargeAt,M,scale. rewrite E. unfold P,h,i.
 destruct z as [|z0].
 - replace (span k (lin3e584_row.rowIndex 0)) with (k+11)%nat by (unfold span,lin3e584_row.rowIndex;lia). exact (lin3e267_merge.mwin5_K k K).
 - exact (lin3e270_merge.higher_merge k (lin3e584_row.rowIndex (S z0)) K ltac:(unfold lin3e584_row.rowIndex;lia)).
Qed.
Lemma charge_mod : exists w,chargeAt P c= -(4*target k i+20)+w*M.
Proof.
 pose proof (lin3e267_small.small_merge k h i K Zk Zh) as E. cbv zeta in E. change (PL k (S (S i))) with P in E. change (lin3e267_law.residue k h i) with c in E. unfold lin3e267_small.shortDm in E.
 assert (Mp:0<M) by apply scale_pos. unfold M,scale in Mp.
 apply Z2N.inj in E;[|apply Z.mod_pos_bound;(clear - Mp P c h i;lia)|apply Z.mod_pos_bound;(clear - Mp P c h i;lia)].
 pose proof (Z.div_mod (12*Z.of_nat P+16+4*c) (4^Z.of_nat (S (S h))) ltac:(clear - Mp P c h i;lia)) as A.
 pose proof (Z.div_mod (-(4*target k i+20)) (4^Z.of_nat (S (S h))) ltac:(lia)) as B.
 exists ((12*Z.of_nat P+16+4*c)/4^Z.of_nat (S (S h))-(-(4*target k i+20))/4^Z.of_nat (S (S h))). unfold chargeAt,M,scale. rewrite E in A. clear - E Mp P c h i;nia.
Qed.
Theorem row_digits x : x mod mZ h=c -> digits P h (startT P x).
Proof.
 intro R. destruct (room_up k i K) as (A & B & C & D). fold P h in A,B,C,D.
 destruct charge_mod as (w & W).
 destruct (scale_div (S (S h)) P ltac:(lia)) as [v V]. fold M in V.
 pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as U. rewrite R in U.
 assert (M4:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
 assert (Mh:M=16*4^Z.of_nat h) by (unfold M,scale;rewrite !Nat2Z.inj_succ,!Z.pow_succ_r by lia;ring).
 split;[exact A|]. exists (4*target k i+20),(8*v-x/mZ h-w).
 split.
 - unfold startT,chargeAt in *. rewrite V. rewrite M4 in W|-*. fold M. rewrite M4. clear - W U. generalize dependent (x/mZ h). intros q U. rewrite U. lia.
 - assert (Sh:scale h=4^Z.of_nat h) by reflexivity. fold M. unfold marginSize. rewrite Sh. lia.
Qed.
Theorem row_good x : x mod mZ h=c -> middle P x -> good P h (startT P x).
Proof.
 intros R [Lo Hi].
 pose proof (row_digits x R) as Dg. destruct (room_up k i K) as (A0 & _). fold P h in A0.
 assert (Ac:clock P (startT P x) 0 P (startT P x)) by (apply first_clock;unfold startT;lia).
 assert (X:0<=startT P x).
 { destruct (Z_le_gt_dec 0 (startT P x));[lia|].
   pose proof (far_enough _ _ _ _ _ _ Dg Ac ltac:(lia) ltac:(lia)).
   unfold startT,marginSize in *. lia. }
 split;[exact Dg|]. split;[exact X|].
 set (a:=chargeAt P c). pose proof window as Wn. fold a in Wn.
 destruct (scale_div (S (S h)) P ltac:(destruct (room_up k i K) as (A & _);fold P h in A;(clear - A0 M P a h i; lia))) as [v V]. fold M in V.
 assert (F:startT P x= -a+(8*v-x/mZ h)*M).
 { pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as U.
   rewrite R in U. unfold startT,a,chargeAt. rewrite V.
   assert (M4:M=4*mZ h) by (unfold M;rewrite scaleS;reflexivity).
   fold M. rewrite M4. clear - U. generalize dependent (x/mZ h). intros q U. rewrite U. lia. }
 split.
 - exact (lin3e774_third.from_window P h a _ Wn X (ex_intro _ _ F)).
 - apply (lin3e774_third.from_window P h a _ Wn);[pose proof (scale_pos (S (S P)));(clear - F H M P X a h; lia)|].
   exists (8*v-x/mZ h+16*v). rewrite F,(scaleS (S P)),(scaleS P),V. fold M. ring.
Qed.
End Row.
(* in the names of a row: the price of profile k z at any date where its digits hold *)
Theorem profile_good k z x : (3<=k)%nat ->
 (2*S (span k (lin3e584_row.rowIndex z))<=lin3e35_kap.PbK k)%nat -> (span k (lin3e584_row.rowIndex z)<=PL k 2)%nat ->
 let d:=lin3e584_row.profile k z in x mod mZ (dh d)=dc d -> middle (dP d) x -> good (dP d) (dh d) (startT (dP d) x).
Proof. intros K A B d. exact (row_good k z K A B x). Qed.
End lin3xu8_good.
