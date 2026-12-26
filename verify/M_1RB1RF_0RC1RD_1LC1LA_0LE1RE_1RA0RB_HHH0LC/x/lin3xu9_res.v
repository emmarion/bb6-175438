(* lin3xu9_res: THE RESIDUE OF THE PRICE AS A PARAMETER.  The cascade's proof uses the digits of a seed at two places only:
   (land) while the value is >= 0 the register lands on a full word; (low) when it goes below zero one more climb is a complete child.
   `Residue G` is those two statements.  Instances: `res_good` (lin3e774_land.good: root, rows) and `res_goodE` (lin3v04_land.goodE: a stop).
   `run_shortG`: the fresh child's run over any Residue.  Register only: no level, no route, no old base. *)
From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi lin3d40_bridge.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3b2_rle lin3s3_ret lin3d25_comp lin3d25_train lin3d28_dd lin3m2_ahalf lin3m3_child lin3s7_blk lin3e9_unit lin3e9_inv lin3e12_ret lin3e12_place lin3e15_psi lin3e17_word lin3e17_abs lin3e17_val lin3e17_ret lin3e20_zone lin3e20_asc lin3e24_end lin3e24_law lin3e108_end lin3d27_death.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_switch lin3e772_res lin3e28_merge lin3e35_hcr lin3e35_kap lin3e35_cst lin3e38_sz lin3e774_residue lin3e774_clock lin3e774_land lin3e774_tail lin3e775_drop lin3e775_base lin3e775_clock lin3e775_short lin3e775_bill lin3e775_finish lin3e775_walk lin3e777_clock lin3e777_path lin3e777_bill lin3xu2_seed.
From L3 Require Import lin3e22_climb lin3e775_fit lin3e774_path lin3v04_land.
Local Notation scale := lin3e774_residue.scale.
Local Notation marginSize := lin3e774_residue.marginSize.

Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.


Definition closed h n M Y := complete h n M Y \/ completeE h n M Y.
Definition seedG (G:nat->nat->Z->Prop) p h s := digits p h s /\ (0<=s -> G p h s).
Definition shiftG (G:nat->nat->Z->Prop) p h x r := (2<=h /\ h<r<=p)%nat /\ seedG G p h x /\ G p h (x+scale (S r)).
Record Residue (G:nat->nat->Z->Prop) : Prop := {
 rs_land : forall p h x t n M T, seedG G p h x -> clock p x t n T -> (3<=M<=S p+t)%nat -> 0<=T<scale (S M) -> exists W, Land M T W;
 rs_low : forall p h x r t n M T, shiftG G p h x r -> clock p x t n T -> M=(r+t)%nat -> (h<=n)%nat ->
  8*scale n<=15*(T+scale (S M)) -> T<0 -> 0<=T+scale (S M) /\ closed h n M (Z.to_N (T+scale (S M))) }.
Theorem res_good : Residue good.
Proof.
 split.
 - intros p h x t n M T [D G] C B U. exact (land_narrow p h x t n M T D G C ltac:(lia) U).
 - intros p h x r t n M T (R & [D G] & G2) C E L B N.
   assert (S0:shiftable p h x r) by (split;[lia|exact (conj D (conj G G2))]).
   destruct (lower_narrow p h x r t n M T S0 C E L B N) as [P K].
   exact (conj P (or_introl K)).
Qed.
Lemma clock_pos p h x t n T : digits p h x -> clock p x t n T -> 0<=T -> 0<=x.
Proof.
 intros _ [_ [_ R]] D. destruct t.
 - change (T=x) in R. lia.
 - destruct R as (m & P & V). pose proof (scale_pos (S n)). rewrite (scaleS (S n)) in V.
   destruct (Z_lt_ge_dec x 0);[|lia]. pose proof (scale_pos (S t)). nia.
Qed.
Lemma scale_64 M : (3<=M)%nat -> exists v,scale M=64*v.
Proof. intro H. destruct (scale_div 3 M H) as [v V]. exists v. rewrite V. change (scale 3) with 64. ring. Qed.
Lemma entry_edge M T W : 0<=T -> entryOK W (Z.to_N T) -> (2<=M)%nat -> T<scale (S M) -> T+4<scale (S M).
Proof.
 intros A [E _] H B. destruct (scale_64 (S M) ltac:(lia)) as [v V].
 pose proof (N.div_mod (Z.to_N T+4) 64 ltac:(lia)) as D. rewrite E in D. lia.
Qed.
Lemma land_goodE p h x t n M T : seedG goodE p h x -> clock p x t n T -> (3<=M<=S p+t)%nat -> 0<=T<scale (S M) -> exists W, Land M T W.
Proof.
 intros [Dig0 G] C B [D U].
 pose proof (clock_pos _ _ _ _ _ _ Dig0 C D) as X. pose proof (proj2 (G X)) as (_ & A & _ & En).
 pose proof (clock_left p h _ _ _ _ Dig0 C D) as J.
 destruct C as [P [Def R]]. destruct t as [|t].
 - change (T=x) in R. subst T. pose proof (entry_edge M x _ X En ltac:(lia) U) as Ed.
   destruct (entry_land M (S p) (Z.to_N x) ltac:(lia) (proj1 (proj2 (proj2 (proj2 A)))) ltac:(
     apply N2Z.inj_lt;rewrite N2Z.inj_add,Z2N.id,p4_NZ by lia;exact Ed) En) as [Z0 F].
   rewrite Z2N.id in F by lia. exists Z0. exact (landF_ok M x _ ltac:(lia) F).
 - destruct R as (m & L & Y). set (M0:=(S p+S t)%nat) in *.
   assert (U0:T<scale (S M0)).
   { assert (scale (S M)<=scale (S M0)) by (unfold scale;apply Z.pow_le_mono_r;lia). lia. }
   assert (F:((Z.to_N T) mod 4=0)%N /\ okW (lowW (Z.to_N T) M0)).
   { exact (slope_later p h (S t) n M0 (Z.to_N T) _ (Z.to_N m) A ltac:(lia) ltac:(lia) (pre_stage _ _ _ _ _ _ _ P eq_refl X D U0 L Y)). }
   assert (H:(Z.to_N T<4^N.of_nat (S M))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact U).
   pose proof (landF_gen _ _ (proj1 F) H (short_word M0 M _ (proj2 B) (proj2 F))) as O. rewrite Z2N.id in O by lia.
   eexists. exact (landF_ok M T _ ltac:(lia) O).
Qed.
Theorem res_goodE : Residue goodE.
Proof.
 split;[exact land_goodE|].
 intros p h x r t n M T (R & [Dig G] & G2) C E L B Neg. pose proof (scale_pos n) as N0.
 split;[lia|]. destruct G2 as (_ & X2 & Sl & _ & En).
 pose proof (far_enough _ _ _ _ _ _ Dig C L Neg) as Gap. pose proof (proj1 Dig) as Sz. unfold marginSize in Gap.
 destruct C as (P & Def & A). destruct t as [|t].
 - right. change (T=x) in A. subst T. replace n with p in * by lia. replace M with r in * by lia.
   exact (narrow_firstE p h _ r X2 Sl En ltac:(lia) ltac:(lia) B ltac:(lia)).
 - left. destruct A as (m & J & V).
   refine (narrow_laterE p h _ (S t) n M _ m X2 Sl P ltac:(lia) L ltac:(lia) B ltac:(lia) J _).
   assert (W:scale (S M)=scale (S t)*scale (S r)) by (rewrite <-scale_add;f_equal;lia).
   rewrite W. clear - V. nia.
Qed.
Lemma closed_run h n M Y w G Tz : (1<=n)%nat -> (6<=G)%N -> Tz-Z.of_N (G-2)=Z.of_N Y -> closed h n M Y ->
 absF M Tz w G (dtsN n)=Some (ZF n M Y,2%N) /\ exists u,NF u /\ ZF n M Y=(u++repCA (h-1))++[pB;pDp;pB].
Proof.
 intros N0 H A [[C F]|[C F]];(split;[|exact F]);[exact (absF_CL n M Y w G Tz N0 H A C)|exact (absF_CLe n M Y w G Tz H A C)].
Qed.
Lemma through_closed h M n w G :
 (1<=n)%nat -> (2<=M)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 aim w G<= -(5*Z.of_nat M+8) -> 0<=aim w G+scale (S M) -> closed h n M (Z.to_N (aim w G+scale (S M))) -> through h M n w G.
Proof.
 intros N0 Big K Len I H Room Pos Cl.
 destruct (switch_run M w G ltac:(lia) K Len I H Room) as (D & U & B & Jump).
 destruct (top_ok M ltac:(lia)) as (Ok & LW & _ & IW).
 set (g:=(G-debit M w)%N) in *. set (W:=topWord M) in *.
 set (Y:=Z.to_N (aim w G+scale (S M))) in *.
 assert (H6:(6<=g)%N) by (unfold g;lia).
 assert (A:aim W g=Z.of_N Y) by (unfold Y;rewrite Z2N.id by exact Pos;exact U).
 destruct (closed_run h n M Y W g (Ev W) N0 H6 A Cl) as (Run & u & Nu & Form).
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
Theorem run_shortG G p h x r : Residue G -> shiftG G p h x r ->
 forall n t M w g, clock p x t n (aim w g) -> M=(r+t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=g)%N ->
 8*scale n<=15*(aim w g+scale (S M)) -> aim w g<scale (S M) -> through h M n w g.
Proof.
 intros Rs Sh. pose proof Sh as (Size & Sd & _). pose proof (proj1 Sd) as Dig.
 induction n as [|n IH];intros t M w g C E L K Len I H B U;[lia|].
 pose proof (proj1 C) as Tot. pose proof (proj1 Dig) as Sz.
 destruct (Z_lt_ge_dec (aim w g) 0) as [Neg|Pos].
 - pose proof (far_enough _ _ _ _ _ _ Dig C L Neg) as Gap. unfold marginSize in Gap.
   destruct (rs_low G Rs p h x r t (S n) M _ Sh C E L B Neg) as [Pos Cl].
   exact (through_closed h M (S n) w g ltac:(lia) ltac:(lia) K Len I H ltac:(lia) Pos Cl).
 - assert (A:0<=aim w g) by lia.
   destruct (rs_land G Rs p h x t (S n) M _ Sd C ltac:(lia) (conj A U)) as [Z Hit].
   assert (Big:(2<=M)%nat) by lia.
   destruct (Land_props _ _ _ Big Hit) as (Ok & Lz & Iz & V).
   pose proof (clock_left _ _ _ _ _ _ Dig C A) as Left.
   assert (G6:(10<=6*LpN n)%N).
   { destruct n;[lia|]. rewrite LpN_S. pose proof (LpN_pos n). lia. }
   assert (Y:aim Z (6*LpN n-4)=4*aim w g-2*scale (S n)).
   { unfold aim in *. unfold scale. pose proof (pow4_L n). lia. }
   apply (absorb_one h M n w g Z Big K Len I H Hit).
   refine (IH (S t) (S M) Z (6*LpN n-4)%N _ ltac:(lia) ltac:(lia) Ok Lz Iz ltac:(lia) _ _).
   + rewrite Y. exact (next_clock _ _ _ _ _ C).
   + rewrite Y,(scaleS (S M)). rewrite (scaleS n) in B |- *. lia.
   + rewrite Y,(scaleS (S M)). pose proof (scale_pos (S n)). lia.
Qed.
Theorem finish_closed p h q n T hb Y w G c v :
 (2<=h<n)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N ->
 (2<=q)%nat -> (q+n<=2*p+1)%nat -> okG w -> length w=q -> (1<=idx w)%N ->
 (6<=G)%N -> aim w G=Y -> 0<=Y -> closed h n q (Z.to_N Y) ->
 Z.of_nat c+Z.of_N (cellsW w)+Z.of_N G+Z.of_nat (hdd hb)= -T-2*Z.of_nat q-6 ->
 exists i m,bill q n T hb Y i m /\ forall g l rr,(4100<=g)%N ->
 live n hb w G c v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g l rr.
Proof.
 intros. match goal with X:closed _ _ _ _ |- _ => destruct X end;[eapply finish_child|eapply finish_childE];eassumption.
Qed.
