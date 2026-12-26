From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From L3 Require Import lin3r20_jumpc lin3e15_psi lin3e17_abs lin3e17_ddj lin3e17_law lin3e19_step lin3e22_climb lin3e22_aend lin3e28_crit lin3r14_win.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3d28_dd lin3s7_blk lin3e9_unit lin3e17_val lin3e19_can lin3e28_merge lin3e28_cert.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
From L3 Require Import lin3e17_law lin3e775_bill lin3e775_finish lin3e774_residue lin3e17_abs lin3e22_climb lin3e28_crit lin3e28_cert lin3e28_merge lin3e772_stage lin3e772_res lin3e774_prefix lin3e774_clock lin3e774_land lin3e774_tail lin3e774_path lin3e774_switch lin3e775_short lin3e775_end lin3e35_hcr.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Local Notation p4 k := (4 ^ N.of_nat k)%N.
Local Notation pow4_S := lin3s7_blk.pow4_S.
Local Notation p4_add := lin3e19_can.p4_add.
Local Notation p4_pos := lin3e19_can.p4_pos.
Local Notation p4_le := lin3e22_aend.p4_le.
Definition slope p h (T:N) :=
 (2<=h)%nat /\ (3*h<=p)%nat /\ (4*N.of_nat (2*p+1)+7<=p4 h)%N /\
 (T mod 4=0)%N /\ ((T/p4 h) mod 4<>3)%N /\ okW (lowW (4*T) (h+1)).
Definition entryOK (W:nat) (T:N) :=
 ((T+4) mod 64=32)%N /\ okW (lowW (T+4) W).
Definition goodE p h x :=
 digits p h x /\ 0<=x /\
 slope p h (Z.to_N x) /\ slope p h (Z.to_N (x+scale (S (S p)))) /\
 entryOK (S p) (Z.to_N x).
Lemma entry_land M W (T:N) : (3<=M<=W)%nat -> (T mod 4=0)%N -> (T+4<p4 (S M))%N ->
 entryOK W T -> exists Z, landF M (Z.of_N T)=Some Z.
Proof.
 intros L H4 Hlt [H64 Ok0].
 pose proof (short_word W M (T+4) (proj2 L) Ok0) as HokT.
 pose proof (lin3e28_cert.lowW_split (T+4) (M-2) 2) as SP. replace (M-2+2)%nat with M in SP by lia.
 assert (E2:lowW (T+4) 2=[pB;pD]).
 { rewrite lin3r20_jumpc.lowW_mod. change (4^N.of_nat 3)%N with 64%N. rewrite H64. reflexivity. }
 rewrite E2 in SP. set (u:=lowW (4*((T+4)/p4 3)) (M-2)) in *.
 assert (Hu:NF u) by apply NF_lowW.
 rewrite SP in HokT.
 assert (HokE:okG (u++[pB;pDp])).
 { apply okW_okG. apply (okW_xfer 1 u Hu [pB;pD] [pB;pDp]);[lia|reflexivity|vm_compute;discriminate|exact HokT|].
   cbn. auto. }
 exists (u++[pC;pB;pB]). apply landF_ent;[lia|exact H4|exact Hlt|exact SP|exact HokE].
Qed.
Lemma entry_window p k0 jw (T0 dm:N) :
 (dm<p4 (S (S jw)))%N -> (T0 mod p4 (S (S jw))=p4 (S (S jw))-dm)%N ->
 mwin true p k0 jw dm=true -> (3*jw<=p)%nat ->
 slope p jw T0 /\ entryOK (S p) T0.
Proof.
 intros Hdm Mod HW Big. unfold mwin in HW. cbv zeta in HW.
 set (M := p4 (S (S jw))) in *.
 apply andb_prop in HW as [HW Hwx]. apply andb_prop in HW as [HW Hdx]. apply andb_prop in HW as [HW Hent].
 apply andb_prop in HW as [HW Hd0]. apply andb_prop in HW as [HW Hd4]. apply andb_prop in HW as [HW Hsz].
 apply andb_prop in HW as [HW Hp]. apply andb_prop in HW as [Hk0 Hkj].
 apply Nat.leb_le in Hk0, Hkj, Hp. apply N.leb_le in Hsz. apply N.eqb_eq in Hd4.
 apply negb_true_iff, N.eqb_neq in Hd0, Hdx.
 assert (Et0:(T0 mod M=(M-dm) mod M)%N).
 { rewrite Mod,N.mod_small by (clear -Hd0 Hdm;lia). reflexivity. }
 assert (Et:((T0+4) mod M=(M+4-dm) mod M)%N).
 { rewrite <- N.Div0.add_mod_idemp_l,Mod.
   replace (M-dm+4)%N with (M+4-dm)%N by (clear -Hdm;lia). reflexivity. }
 assert (Hd4':(T0 mod 4=0)%N).
 { assert (F:((T0 mod M) mod 4=T0 mod 4)%N).
   { unfold M. rewrite pow4_S. apply mod_mod_mul. discriminate. }
   rewrite <-F,Mod. pose proof (N.div_mod dm 4 ltac:(lia)) as A.
   rewrite Hd4,N.add_0_r in A. rewrite A. unfold M. rewrite pow4_S. apply sub_mod4.
   unfold M in Hdm. rewrite pow4_S in Hdm. clear -A Hdm. lia. }
 rewrite <- Et0 in Hdx,Hwx. unfold M in Hdx, Hwx.
 rewrite (digit_mod T0 jw (S (S jw)) ltac:(clear; lia)) in Hdx.
 assert (Hwj : okW (lowW (4 * T0) (jw + 1))).
 { apply okb_ok in Hwx. replace (jw + 1)%nat with (S jw) in * by (clear; lia).
   rewrite lin3r20_jumpc.lowW_mod in Hwx |- *. rewrite N.Div0.mul_mod_idemp_r in Hwx. exact Hwx. }
 assert (Hjq : (S jw <= S p)%nat) by (clear - Hp; lia).
 rewrite <- Et in Hent.
 apply andb_prop in Hent as [H64 Hcr]. apply N.eqb_eq in H64.
 destruct (crB4_spec _ _ _ Hcr) as [Hw1 Hc1]. unfold M in Hw1,Hc1. rewrite <- lin3r20_jumpc.lowW_mod in Hw1,Hc1.
 assert (E64 : ((T0 + 4) mod 64 = 32)%N).
 { rewrite <- H64. symmetry. unfold M. replace (p4 (S (S jw))) with (64 * p4 (jw - 1))%N.
   - apply mod_mod_mul. discriminate.
   - change 64%N with (p4 3). rewrite <- p4_add. f_equal. f_equal. clear - Hk0 Hkj. lia. }
 assert (Sz:(4*N.of_nat (2*p+1)+7<=p4 jw)%N).
 { assert (D:(N.of_nat k0<=N.of_nat jw)%N) by (clear -Hkj;lia).
   assert (D4:(4<>0)%N) by discriminate.
   exact (N.le_trans _ _ _ Hsz (N.pow_le_mono_r 4 _ _ D4 D)). }
 split.
 - assert (H2:(2<=jw)%nat) by (clear -Hk0 Hkj;lia).
   exact (conj H2 (conj Big (conj Sz (conj Hd4' (conj Hdx Hwj))))).
 - exact (conj E64 (okW_win (T0 + 4) (S p) (S jw) Hjq Hw1 Hc1)).
Qed.
Lemma from_windowE P k0 h A T :
 let M:=scale (S (S h)) in
 mwin true P k0 h (Z.to_N (A mod M))=true -> (3*h<=P)%nat ->
 0<=T -> (exists z,T= -A+z*M) ->
 slope P h (Z.to_N T) /\ entryOK (S P) (Z.to_N T).
Proof.
 intros M W Big H [z E]. pose proof (scale_pos (S (S h))) as L. fold M in L.
 pose proof (proj2 (window_sign _ _ _ _ _ W)) as B. fold (scale (S (S h))) in B;fold M in B.
 pose proof (Z.mod_pos_bound A M L) as D.
 refine (entry_window P k0 h _ _ _ _ W Big).
 - apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact (proj2 D).
 - apply N2Z.inj. rewrite N2Z.inj_mod by (pose proof (p4_pos (S (S h)));lia).
   rewrite N2Z.inj_sub by (apply N2Z.inj_le;rewrite Z2N.id,p4_NZ by lia;fold (scale (S (S h)));fold M;lia).
   rewrite !p4_NZ,!Z2N.id by lia. fold (scale (S (S h)));fold M. rewrite E,Z.mod_add by lia.
   apply Z.mod_opp_l_nz;lia.
Qed.
Lemma slope_later p h t n M T x m :
 slope p h x -> (1<=t)%nat -> (h<=n)%nat -> PrefixStage p x t n M T m ->
 (T mod 4=0)%N /\ okW (lowW T M).
Proof.
 intros (H & J & Size & Mod & Dig & W) T0 L C.
 split;[exact (prefix_mod4 p h h x ltac:(lia) ltac:(lia) ltac:(lia) Size Mod Dig _ _ _ _ _ C)|].
 destruct (Nat.lt_ge_cases t h) as [H0|H0].
 - exact (prefix_W p h h 1 x ltac:(lia) ltac:(lia) ltac:(lia) Size Mod Dig W t n M T m C T0 H0).
 - exact (prefix_D p h h x ltac:(lia) ltac:(lia) ltac:(lia) Size Mod Dig t n M T m C H0 L).
Qed.
Theorem land_beforeE p h x t n M T :
 goodE p h x -> clock p x t n T -> M=(S p+t)%nat -> 0<=T ->
 exists W, Land M T W.
Proof.
 intros [(Size & Dig) [X [A [B En]]]] C E D.
 pose proof (clock_left p h _ _ _ _ (conj Size Dig) C D) as J.
 destruct C as [P [Def R]].
 assert (U:T<scale (S M)).
 { assert (H:scale n<=scale (S M)) by (unfold scale;apply Z.pow_le_mono_r;lia).
   pose proof (scale_pos t). lia. }
 destruct t as [|t].
 - change (T=x) in R. subst T. rewrite Nat.add_0_r in E. subst M.
   assert (N0:n=p) by lia. subst n. change (scale 0) with 1 in Def.
   destruct (entry_land (S p) (S p) (Z.to_N x) ltac:(lia) (proj1 (proj2 (proj2 (proj2 A)))) ltac:(
     apply N2Z.inj_lt;rewrite N2Z.inj_add,Z2N.id,p4_NZ by lia;fold (scale (S (S p)));
     rewrite !scaleS;pose proof (scale_pos p);change (Z.of_N 4) with 4;lia) En) as [Z0 F].
   rewrite Z2N.id in F by lia. exists Z0. exact (landF_ok (S p) x _ ltac:(lia) F).
 - destruct R as (m & L & Y).
   assert (F:((Z.to_N T) mod 4=0)%N /\ okW (lowW (Z.to_N T) M)).
   { exact (slope_later p h (S t) n M (Z.to_N T) _ (Z.to_N m) A ltac:(lia) ltac:(lia) (pre_stage _ _ _ _ _ _ _ P E X D U L Y)). }
   assert (H:(Z.to_N T<p4 (S M))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact U).
   pose proof (landF_gen _ _ (proj1 F) H (proj2 F)) as O. rewrite Z2N.id in O by lia.
   eexists. exact (landF_ok M T _ ltac:(lia) O).
Qed.
Theorem lower_tailE p h x t n M T :
 goodE p h x -> clock p x t n T -> M=(S p+t)%nat -> (h<=n)%nat ->
 -2*scale (S n)<=T<0 ->
 let Y:=Z.to_N (T+scale (S M)) in
 0<=T+scale (S M) /\ CL n M Y /\
 exists u,NF u /\ ZF n M Y=(u++repCA (h-1))++[pB;pDp;pB].
Proof.
 intros [(Size & _) [X [_ [(H & J & Sz & Mod & Dig & W) _]]]] [P [Def R]] E Left [Lo Neg] Y.
 destruct t as [|r];[change (T=x) in R;lia|].
 set (t:=S r) in *. destruct R as (m & L & V).
 assert (B:scale (S M)=scale t*scale (S (S p))).
 { rewrite <-scale_add. f_equal. lia. }
 assert (Q:scale (S (S (S n)))<=scale (S M)).
 { unfold scale. apply Z.pow_le_mono_r;clear -E P t;unfold t in *;lia. }
 rewrite (scaleS (S (S n))), (scaleS (S n)) in Q.
 pose proof (scale_pos (S n)) as U.
 assert (Pos:0<=T+scale (S M)) by lia.
 split;[exact Pos|].
 assert (A:BorrowStage p (Z.to_N (x+scale (S (S p)))) t n M Y (Z.to_N m)).
 { assert (V2:T+scale (S M)+scale (S (S n))*m=scale t*(x+scale (S (S p)))+2*scale (S n)).
   { rewrite B. nia. }
   destruct (pre_stage p (x+scale (S (S p))) t n M (T+scale (S M)) m P E ltac:(pose proof (scale_pos (S (S p)));lia)
      Pos ltac:(lia) L V2) as (_ & _ & _ & Eq & Top).
   unfold BorrowStage. split;[exact P|]. split;[exact E|]. split;[lia|].
   split;[exact Eq|]. split;[|exact Top].
   apply N2Z.inj_le. unfold Y. rewrite !N2Z.inj_mul,Z2N.id,p4_NZ by lia.
   change (Z.of_N 8) with 8. change (Z.of_N 15) with 15. fold (scale n).
   rewrite (scaleS n) in Lo,U,Q. lia. }
 exact (borrow_from p h h 1 _ ltac:(lia) ltac:(lia) ltac:(lia) Sz Mod Dig W t n M Y _ A ltac:(unfold t;lia) Left).
Qed.
Theorem switch_tailE p h x t n M w G :
 goodE p h x -> clock p x t n (aim w G) -> M=(S p+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 -2*scale (S n)<=aim w G<0 -> through h M n w G.
Proof.
 intros Good C E L K Len I H Neg.
 pose proof (far_enough _ _ _ _ _ _ (proj1 Good) C L (proj2 Neg)) as Gap.
 pose proof (proj1 C) as Tot.
 assert (Big:(2<=M)%nat) by (pose proof (proj1 (proj1 Good));lia).
 assert (Room:aim w G<= -(5*Z.of_nat M+8)) by (unfold marginSize in Gap;lia).
 destruct (switch_run M w G ltac:(lia) K Len I H Room) as (D & U & B & Jump).
 destruct (lower_tailE p h x t n M _ Good C E L Neg) as (Pos & CL0 & u & Nu & Form).
 destruct (top_ok M ltac:(lia)) as (Ok & LW & _ & IW).
 set (g:=(G-debit M w)%N) in *. set (W:=topWord M) in *.
 set (Y:=Z.to_N (aim w G+scale (S M))) in *.
 assert (N0:(1<=n)%nat) by (pose proof (proj1 (proj1 (proj2 (proj2 Good))));lia).
 assert (H6:(6<=g)%N) by (unfold g;lia).
 assert (A:aim W g=Z.of_N Y) by (unfold Y;rewrite Z2N.id by exact Pos;exact U).
 pose proof (absF_CL n M _ W g (Ev W) N0 H6 A CL0) as Run.
 set (Zf:=ZF n M Y) in *.
 assert (EvEq:absT (Ev W) g (dtsN n)=absT (Ev w+scale (S M)) G (dtsN n)).
 { destruct n as [|r];[lia|]. cbn [dtsN absT]. unfold aim in U. f_equal. lia. }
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
Theorem run_clockE p h x :
 goodE p h x ->
 forall n t M w G, clock p x t n (aim w G) -> M=(S p+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 -2*scale (S n)<=aim w G -> through h M n w G.
Proof.
 intros Good. pose proof (proj1 (proj1 Good)) as Size.
 induction n as [|n IH];intros t M w G C E L K Len I H B.
 - pose proof (proj1 (proj1 (proj2 (proj2 Good))));lia.
 - destruct (Z_lt_ge_dec (aim w G) 0) as [Neg|Pos].
   + exact (switch_tailE _ _ _ _ _ _ _ _ Good C E L K Len I H (conj B Neg)).
   + assert (A:0<=aim w G) by lia.
     destruct (land_beforeE _ _ _ _ _ _ _ Good C E A) as [Z Hit].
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
Definition CLe (n M:nat) (T:N) : Prop :=
 match n with
 | S (S n') => (exists Z,landF M (Z.of_N T)=Some Z) /\
     (2*p4 (S (S n'))<=4*T)%N /\ CL (S n') (S M) (4*T-2*p4 (S (S n')))
 | _ => False
 end.
Lemma absF_CLe n M T w G (Tz:Z) : (6<=G)%N ->
 Tz-Z.of_N (G-2)=Z.of_N T -> CLe n M T -> absF M Tz w G (dtsN n)=Some (ZF n M T,2%N).
Proof.
 intros HG ET HC. destruct n as [|[|n]];[contradiction|contradiction|].
 destruct HC as ([Z0 Hit] & Hge & HC).
 cbn [dtsN]. rewrite !lin3e0_fastphi.LpF_eq.
 pose proof (LpN_pos (S n)) as HLp.
 cbn [absF].
 assert (B:((6 <=? G)%N && (4 <=? 6 * LpN (S n))%N)%bool = true)
   by (apply andb_true_intro; split; apply N.leb_le; lia).
 rewrite B,ET,Hit.
 change (ZF (S (S n)) M T) with (ZF (S n) (S M) (4 * T - 2 * p4 (S (S n)))).
 pose proof (absF_CL (S n) (S M) (4*T-2*p4 (S (S n)))%N Z0 (6*LpN (S n)-4)%N (4*Z.of_N T-8)
   ltac:(lia) ltac:(pose proof (LpN_S n);pose proof (LpN_pos n);lia)) as F.
 cbn [dtsN] in F. rewrite !lin3e0_fastphi.LpF_eq in F. apply F;[|exact HC].
 pose proof (six_LpN (S n)) as E6. lia.
Qed.
Definition completeE h n M Y :=
 CLe n M Y /\ exists u,NF u /\ ZF n M Y=(u++repCA (h-1))++[pB;pDp;pB].
Lemma narrow_lastE p h t W M Y m x :
 slope p h x -> BorrowStage p x t h W Y m ->
 (h<t)%nat -> (h<M<=W)%nat -> (Y<p4 (S M))%N -> complete h h M Y.
Proof.
 intros D A J L U. pose proof D as (H & S0 & B & X & Dig & _).
 destruct (borrow_word p h h x ltac:(lia) ltac:(lia) ltac:(lia) B X Dig _ _ _ _ _ A J)
    as (u & Nu & E & V).
 destruct (slope_later p h t h W Y x m D ltac:(lia) ltac:(lia)
    ltac:(destruct A as (? & ? & ? & ? & ? & ?);repeat split;assumption)) as [Mod Ok].
 assert (K:okW (lowW Y M)) by exact (short_word W M Y (proj2 L) Ok).
 destruct (lowW_hi (M-S h) (S h) Y) as [w F]. replace (M-S h+S h)%nat with M in F by lia.
 assert (R:lowW Y (S h)=[pB]++repeat pD h).
 { rewrite <-V. apply lowW_eq.
   - constructor;[reflexivity|]. apply Forall_forall. intros a H0. apply repeat_spec in H0. subst a. reflexivity.
   - cbn [length app]. rewrite repeat_length. reflexivity. }
 rewrite R in F. pose proof (NF_lowW Y M) as N0. rewrite F in N0.
 apply NF_app in N0. rewrite F in K.
 assert (Val:Tv (w++[pB]++repeat pD h)=Y).
 { rewrite <-F. pose proof (Tv_lowW Y M) as A0. rewrite Mod,N.mod_small in A0 by exact U. lia. }
 destruct h as [|r];[lia|].
 destruct (cl_C r M w (proj1 N0) K ltac:(rewrite <-F;apply lowW_length)) as [C Z].
 rewrite Val in C,Z. split;[exact C|]. exists w. rewrite Nat.sub_1_r. exact (conj (proj1 N0) Z).
Qed.
Theorem narrow_restE p h x : slope p h x ->
 forall d t n W M Y m, (n=h+d)%nat -> (1<=t)%nat -> BorrowStage p x t n W Y m ->
 (h<M<=W)%nat -> (Y<p4 (S M))%N -> complete h n M Y.
Proof.
 intro D. pose proof D as (H & S0 & Size & Mod0 & Dig & _).
 induction d as [|d IH];intros t n W M Y m E T A L U.
 - replace n with h in * by lia. pose proof (proj1 A).
   exact (narrow_lastE _ _ _ _ _ _ _ _ D A ltac:(lia) L U).
 - destruct n as [|n];[lia|].
   destruct (borrow_next p h h x ltac:(lia) ltac:(lia) ltac:(lia) Size Mod0 Dig t n W Y m A) as [K B].
   assert (U1:(4*Y-2*p4 (S n)<p4 (S (S M)))%N) by (rewrite (pow4_S (S M));lia).
   destruct (IH (S t) n (S W) (S M) _ _ ltac:(lia) ltac:(lia) B ltac:(lia) U1) as [C Z].
   destruct (slope_later p h t (S n) W Y x m D T ltac:(lia)
     ltac:(destruct A as (? & ? & ? & ? & ? & ?);repeat split;assumption)) as [Mod Ok].
   destruct n as [|n];[lia|]. split;[|exact Z].
   exact (conj Mod (conj U (conj (short_word W M Y (proj2 L) Ok) (conj K C)))).
Qed.
Lemma narrow_laterE p h x t n M Y m :
 0<=x -> slope p h (Z.to_N x) -> (t+n=p)%nat -> (1<=t)%nat -> (h<=n)%nat -> (h<M<=S p+t)%nat ->
 8*scale n<=15*Y -> Y<scale (S M) ->
 1<=m -> Y+scale (S (S n))*m=scale t*x+2*scale (S n) ->
 complete h n M (Z.to_N Y).
Proof.
 intros X D E T L U B F I Eq.
 pose proof (scale_pos n) as Pos.
 assert (H:scale (S M)<=scale (S (S p+t))) by (unfold scale;apply Z.pow_le_mono_r;lia).
 assert (C:BorrowStage p (Z.to_N x) t n (S p+t) (Z.to_N Y) (Z.to_N m)).
 { destruct (pre_stage p x t n (S p+t) Y m E eq_refl X ltac:(lia) ltac:(lia) I Eq)
      as (R & A & J & V & Top).
   split;[exact E|]. split;[exact A|]. split;[exact J|]. split;[exact V|]. split;[|exact Top].
   apply N2Z.inj_le. rewrite !N2Z.inj_mul,p4_NZ,Z2N.id by lia. exact B. }
 refine (narrow_restE p h _ D (n-h) t n _ M _ _ ltac:(lia) T C U _).
 apply N2Z.inj_lt. rewrite Z2N.id,p4_NZ by lia. exact F.
Qed.
Lemma narrow_firstE p h x M :
 0<=x -> slope p h (Z.to_N x) -> entryOK (S p) (Z.to_N x) -> (h<M<=S p)%nat -> (3<=M)%nat ->
 8*scale p<=15*x -> x+4<scale (S M) -> completeE h p M (Z.to_N x).
Proof.
 intros X R En L M3 Low Hi.
 pose proof R as (H & Size & _ & Mod & _).
 destruct p as [|p];[lia|].
 pose proof (scale_pos p).
 assert (B:8*scale p<=15*(4*x-2*scale (S p))) by (rewrite scaleS in Low |- *;lia).
 assert (F:4*x-2*scale (S p)<scale (S (S M))) by (rewrite (scaleS (S M)),(scaleS p);lia).
 assert (C:complete h p (S M) (Z.to_N (4*x-2*scale (S p)))).
 { refine (narrow_laterE (S p) h x 1 p (S M) _ 1 X R ltac:(lia) ltac:(lia) ltac:(lia)
     ltac:(lia) B F ltac:(lia) _). rewrite (scaleS (S p)). change (scale 1) with 4. lia. }
 assert (Y:(2*(4^N.of_nat (S p))<=4*Z.to_N x)%N).
 { apply N2Z.inj_le. rewrite !N2Z.inj_mul,p4_NZ,Z2N.id by lia. fold (scale (S p)).
   change (Z.of_N 2) with 2. change (Z.of_N 4) with 4. rewrite (scaleS p) in *;lia. }
 replace (Z.to_N (4*x-2*scale (S p))) with (4*Z.to_N x-2*(4^N.of_nat (S p)))%N in C.
 2:{ apply N2Z.inj. rewrite N2Z.inj_sub by exact Y. rewrite !N2Z.inj_mul,p4_NZ,!Z2N.id by (try rewrite (scaleS p) in *;lia). reflexivity. }
 destruct p;[lia|]. split;[|exact (proj2 C)].
 split;[|exact (conj Y (proj1 C))].
 apply (entry_land M (S (S (S p))) _ ltac:(lia) Mod);[|exact En].
 apply N2Z.inj_lt. rewrite N2Z.inj_add,Z2N.id,p4_NZ by lia. exact Hi.
Qed.
Theorem finish_childE p h q n T hb Y w G c v :
 (2<=h<n)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N ->
 (2<=q)%nat -> (q+n<=2*p+1)%nat -> okG w -> length w=q -> (1<=idx w)%N ->
 (6<=G)%N -> aim w G=Y -> 0<=Y -> completeE h n q (Z.to_N Y) ->
 Z.of_nat c+Z.of_N (cellsW w)+Z.of_N G+Z.of_nat (hdd hb)= -T-2*Z.of_nat q-6 ->
 exists i m,bill q n T hb Y i m /\ forall g l rr,(4100<=g)%N ->
 live n hb w G c v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g l rr.
Proof.
 intros H Size Big Cap K L I D A Pos [CL0 (u & Nu & Form)] B.
 assert (J:aim w G=Z.of_N (Z.to_N Y)) by (rewrite Z2N.id by lia;exact A).
 pose proof (absF_CLe n q _ w G (Ev w) D J CL0) as Full. rewrite Form in Full.
 set (W:=(u++repCA (h-1))++[pB;pDp;pB]) in *.
 destruct (e17_absorb q w G _ _ _ hb 0inf c 0inf Big K L I Full)
   as (Kw & Len & Iw & V & b & C & _).
 rewrite dtsN_length in Len.
 assert (Cost:Z.of_nat b+Z.of_N (cellsW W)+Z.of_nat (hdd hb)=
    Z.of_N (qK (n-1))-T-2*Z.of_nat q-2).
 { rewrite absQ_G in C by lia. lia. }
 assert (Enough:(62<=N.of_nat b)%N).
 { pose proof (cellsW_le3 W) as U. rewrite Len in U. rewrite absQ_G in C by lia.
   pose proof (qK_ge (n-1)) as F. pose proof (p4_le h (n-1)%nat ltac:(lia)) as R.
   clear -U F R C Size H Cap. lia. }
 destruct (variable_end p h hb u b 4100 0inf 0inf (q+n) (proj1 H) Size Nu Len Cap Enough ltac:(clear;lia))
   as (Nf & Lf & O & _).
 exists (idx (wEof hb (u++repCA (h-1)))),(N.of_nat b+9)%N. split.
 - refine (bill_exact q n T hb Y (u++repCA (h-1)) (N.of_nat b) Nf Lf O _ _).
   + rewrite absT_G in V by lia. unfold aim in A. unfold afterValue,scale. rewrite <-A. exact V.
   + rewrite nat_N_Z. exact Cost.
 - intros g l rr M.
   destruct (e17_absorb q w G _ _ _ hb (ls l [2%nat;Z.to_nat v]) c (Dd *> [S0]^^(N.to_nat g) *> rr)
      Big K L I Full) as (_ & _ & _ & _ & a & Price & Path).
   replace a with b in Path by lia.
   eapply evstep_progress_trans;[exact Path|].
   exact (proj2 (proj2 (proj2 (variable_end p h hb u b g (ls l [2%nat;Z.to_nat v]) rr (q+n) (proj1 H) Size Nu Len Cap Enough M)))).
Qed.
