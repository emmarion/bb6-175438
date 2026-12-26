From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3e15_psi lin3s7_blk lin3e9_unit lin3e9_inv lin3e17_val lin3e17_word lin3e17_abs lin3e17_ddj lin3e17_law lin3e22_climb lin3e22_aend lin3e35_hcr lin3e35_kap lin3e35_wok lin3e28_merge.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e774_residue lin3e774_clock lin3e774_switch lin3e774_land lin3e774_tail lin3e774_path lin3e772_res lin3e775_bill lin3e775_short lin3e775_end lin3e775_finish lin3e775_drop lin3e775_base lin3v04_land lin3v04_base lin3e108_end lin3e772_index lin3e767_cross lin3e40_w4.
From L3 Require Import lin3xd9_head.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque KR.
(* lin3xt4_mhead: THE MERGED TOKEN'S RUN THROUGH THE WHOLE TRAIN P, for the WHOLE full-merge regime (ROUTE-FREE, every ka >= 3).
   Token word of length q = P-1 in front of the train; Y = mergeAim = 33*4^P - chargeAt P x is its aim at the first marker.  lin3xd9_head.through_switch asks 0 <= Y and 2Y < 4^P.  Here
     -7/15 4^P <= Y < 0        it switches at once                              (switch_first)
     0 <= Y < 8/15 4^P         it lands on some markers, then switches          (later_run, induction over the landing index t)
     8/15 4^P <= Y < 4^P       it lands on EVERY marker and never switches      (lin3v04_land.finish_childE)
   and the bill and the end are the SAME in all three (merge_finish).  In R: 1200/251 <= R < 5; the inner edges are 160/33 and about 4.9281. *)
Definition aimWide ka x := -7*scale (PK ka)<=15*mergeAim ka x /\ mergeAim ka x+64*Z.of_nat (PK ka)+1000<=scale (PK ka).
(* a switch in front of n markers, given that the landings after it are complete (first landing of entry kind or not) *)
Lemma switch_any h M n w G :
 (2<=M)%nat -> (1<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 aim w G<= -(5*Z.of_nat M+8) -> 0<=aim w G+scale (S M) ->
 completeE h n M (Z.to_N (aim w G+scale (S M))) \/ complete h n M (Z.to_N (aim w G+scale (S M))) -> through h M n w G.
Proof.
 intros Big N0 K Len I H Room Pos Cl.
 destruct (switch_run M w G ltac:(lia) K Len I H Room) as (D & U & B & Jump).
 destruct (top_ok M ltac:(lia)) as (Ok & LW & _ & IW).
 set (g:=(G-debit M w)%N) in *. set (W:=topWord M) in *.
 set (Y:=Z.to_N (aim w G+scale (S M))) in *.
 assert (H6:(6<=g)%N) by (unfold g;lia).
 assert (A:aim W g=Z.of_N Y) by (unfold Y;rewrite Z2N.id by exact Pos;exact U).
 set (Zf:=ZF n M Y) in *.
 assert (Fin:absF M (Ev W) W g (dtsN n)=Some (Zf,2%N) /\ exists u,NF u /\ Zf=(u++repCA (h-1))++[pB;pDp;pB]).
 { destruct Cl as [(C & F)|(C & F)].
   - split;[exact (absF_CLe n M _ W g (Ev W) H6 A C)|exact F].
   - split;[exact (absF_CL n M _ W g (Ev W) N0 H6 A C)|exact F]. }
 destruct Fin as (Run & u & Nu & Form).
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
Section Run.
Variables (p h q:nat) (x:Z).
Hypothesis Pq : p=S q.
Hypothesis Q2 : (100<=q)%nat.
Hypothesis Good : 0<=x -> goodE p h x.
Hypothesis Dig : digits p h x.
Hypothesis Next : goodE p h (x+scale p).
(* INDUCTION OVER THE LANDING INDEX t: after t >= 1 landings the word has length q+t (one less than in lin3v04_land.run_clockE, where it is p+1+t) *)
Theorem later_run : 0<=x -> forall n t M w G, clock p x t n (aim w G) -> M=(q+t)%nat -> (1<=t)%nat ->
 (h<=n)%nat -> okG w -> length w=M -> (1<=idx w)%N -> (6<=G)%N ->
 -2*scale (S n)<=aim w G -> through h M n w G.
Proof.
 intros X. specialize (Good X). destruct Good as (_ & _ & Sl & _ & _).
 destruct Next as (_ & X2 & Sl2 & _ & _).
 pose proof (proj1 Dig) as Size. pose proof (proj1 Sl) as H2.
 induction n as [|n IH];intros t M w G C E T1 L K Len I H B;[lia|].
 pose proof C as (Tot & Def & Form).
 rewrite (proj2 (Nat.eqb_neq t 0) ltac:(lia)) in Form.
 destruct Form as (m & M1 & V).
 assert (Bd:(h<M<=S p+t)%nat) by lia.
 assert (SM:scale (S M)=scale t*scale p) by (rewrite <-scale_add;f_equal;lia).
 destruct (Z_lt_ge_dec (aim w G) 0) as [Neg|Pos].
 - pose proof (far_enough _ _ _ _ _ _ Dig C L Neg) as Gap. unfold marginSize in Gap.
   assert (J:scale (S (S (S n)))<=scale (S M)) by (unfold scale;apply Z.pow_le_mono_r;lia).
   rewrite (scaleS (S (S n))) in J. rewrite (scaleS (S n)) in J,B. pose proof (scale_pos (S n)) as S0.
   apply (switch_any h M (S n) w G ltac:(lia) ltac:(lia) K Len I H ltac:(lia) ltac:(lia)). right.
   assert (B8:8*scale (S n)<=15*(aim w G+scale (S M))) by lia.
   assert (Up:aim w G+scale (S M)<scale (S M)) by lia.
   refine (narrow_laterE p h (x+scale p) t (S n) M _ m X2 Sl2 Tot T1 L Bd B8 Up M1 _).
   rewrite SM. rewrite Z.mul_add_distr_l. lia.
 - assert (A:0<=aim w G) by lia.
   pose proof (clock_left _ _ _ _ _ _ Dig C A) as Left.
   assert (U:aim w G<scale (S M)).
   { assert (scale (S n)<=scale (S M)) by (unfold scale;apply Z.pow_le_mono_r;lia).
     pose proof (scale_pos t). pose proof (scale_pos (S n)). lia. }
   assert (Hit:exists Z0,Land M (aim w G) Z0).
   { assert (U1:aim w G<scale (S (S p+t))).
     { assert (scale (S M)<=scale (S (S p+t))) by (unfold scale;apply Z.pow_le_mono_r;lia). lia. }
     destruct (slope_later p h t (S n) (S p+t) _ _ _ Sl T1 ltac:(lia)
       (pre_stage p x t (S n) (S p+t) (aim w G) m Tot eq_refl X A U1 M1 V)) as (F1 & F2).
     assert (F3:(Z.to_N (aim w G)<p4 (S M))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact U).
     pose proof (landF_gen _ _ F1 F3 (short_word (S p+t) M _ ltac:(lia) F2)) as O. rewrite Z2N.id in O by lia.
     eexists. exact (landF_ok M _ _ ltac:(lia) O). }
   destruct Hit as [Z Hit]. assert (Big:(2<=M)%nat) by lia.
   destruct (Land_props _ _ _ Big Hit) as (Ok & Lz & Iz & Vz).
   assert (G6:(10<=6*LpN n)%N).
   { destruct n;[lia|]. rewrite LpN_S. pose proof (LpN_pos n). lia. }
   assert (Y:aim Z (6*LpN n-4)=4*aim w G-2*scale (S n)).
   { unfold aim in *. unfold scale. pose proof (pow4_L n). lia. }
   apply (absorb_one h M n w G Z Big K Len I H Hit).
   refine (IH (S t) (S M) Z (6*LpN n-4)%N _ ltac:(lia) ltac:(lia) ltac:(lia) Ok Lz Iz ltac:(lia) ltac:(lia)).
   rewrite Y. exact (next_clock _ _ _ _ _ C).
Qed.
(* from the first marker on, below 8/15 *)
Theorem first_run w G : -7*scale p<=15*x -> 15*x<8*scale p ->
 okG w -> length w=q -> (1<=idx w)%N -> (6<=G)%N -> aim w G=x -> through h q p w G.
Proof.
 intros Lo Hi K Len I H A.
 destruct Next as (_ & X2 & Sl2 & _ & En2). pose proof (proj1 Dig) as Size. pose proof (proj1 Sl2) as H2.
 assert (C0:clock p x 0 p x) by (apply first_clock;exact Hi).
 destruct (Z_lt_ge_dec x 0) as [Neg|Pos].
 - pose proof (far_enough _ _ _ _ _ _ Dig C0 ltac:(lia) Neg) as Gap. unfold marginSize in Gap.
   apply (switch_any h q p w G ltac:(lia) ltac:(lia) K Len I H ltac:(lia) ltac:(rewrite A,<-Pq;lia)). left.
   rewrite A,<-Pq. exact (narrow_firstE p h (x+scale p) q X2 Sl2 En2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite <-Pq;lia)).
 - assert (X:0<=x) by lia. destruct (Good X) as (_ & _ & Sl & _ & En).
   assert (Sc:256<=scale p) by (change 256 with (scale 4);unfold scale;apply Z.pow_le_mono_r;lia).
   destruct (entry_land q (S p) (Z.to_N x) ltac:(lia) (proj1 (proj2 (proj2 (proj2 Sl))))) as [Z0 F];[|exact En|].
   { apply N2Z.inj_lt. rewrite N2Z.inj_add,Z2N.id,p4_NZ by lia. fold (scale (S q)). rewrite <-Pq. change (Z.of_N 4) with 4. lia. }
   rewrite Z2N.id in F by lia.
   assert (Hit:Land q (aim w G) Z0) by (rewrite A;exact (landF_ok q x _ ltac:(lia) F)).
   destruct (Land_props q _ _ ltac:(lia) Hit) as (Ok0 & Lz & Iz & V).
   pose proof (LpN_ge5 q ltac:(lia)) as L5.
   assert (Y:aim Z0 (6*LpN q-4)=4*x-2*scale (S q)).
   { rewrite <-A. unfold aim in V |- *. pose proof (pow4_L q) as E. fold (scale (S q)) in E. lia. }
   rewrite Pq. apply (absorb_one h q q w G Z0 ltac:(lia) K Len I H Hit).
   refine (later_run X q 1 (S q) Z0 (6*LpN q-4)%N _ ltac:(lia) ltac:(lia) ltac:(lia) Ok0 Lz Iz ltac:(lia) ltac:(rewrite Y;lia)).
   rewrite Y. apply (next_clock p x 0 q). rewrite <-Pq. exact C0.
Qed.
End Run.
(* THE END: the bill of the merged token over the whole regime *)
Theorem merge_finish ka x T w G c v :
 let P:=PK ka in let q:=(P-1)%nat in let Y:=mergeAim ka x in
 (3<=ka)%nat -> x mod mZ (hK ka)=clK ka -> aimWide ka x ->
 okG w -> length w=q -> (1<=idx w)%N -> (6<=G)%N -> aim w G=Y ->
 Z.of_nat c+Z.of_N (cellsW w)+Z.of_N G= -T-2*Z.of_nat q-6 ->
 exists i m,bill q P T true Y i m /\ forall g l rr,(4100<=g)%N ->
 live P true w G c v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q P v i m g l rr.
Proof.
 intros P q Y K Mod (Lo & Hi) Ok Len Idx HG A B.
 destruct (scaleP ka K) as (r & R & H & H3 & Bq). fold P in R,H,H3,Lo,Hi. fold Y in Lo,Hi.
 assert (Q:q=r) by (unfold q;lia). clearbody q. subst r.
 pose proof (scale_pos P) as SP.
 destruct (base_seed ka x 33 K Mod) as (Dg & Gd). fold P in Dg,Gd.
 change (33*scale P-chargeAt P x) with Y in Dg,Gd.
 destruct (base_seed ka x 34 K Mod) as (_ & Gd2). fold P in Gd2.
 assert (Y2:34*scale P-chargeAt P x=Y+scale P) by (unfold Y,mergeAim;fold P;ring).
 rewrite Y2 in Gd2. specialize (Gd2 ltac:(lia)).
 assert (Size:(4*N.of_nat (2*P+1)+7<=4^N.of_nat (hK ka))%N) by exact (proj1 (proj2 (proj2 (proj1 (proj2 (proj2 Gd2)))))).
 destruct (Z_lt_ge_dec (15*Y) (8*scale P)) as [Low|High].
 - pose proof (first_run P (hK ka) q Y R Bq Gd Dg Gd2 w G Lo Low Ok Len Idx HG A) as Th.
   exact (finish_through P (hK ka) q P T Y w G c v ltac:(lia) ltac:(lia) Size ltac:(lia) ltac:(lia) HG A Th B).
 - destruct (Gd ltac:(lia)) as (_ & Y0 & Sl & _ & En).
   refine (finish_childE P (hK ka) q P T true Y w G c v ltac:(lia) Size ltac:(lia) ltac:(lia) Ok Len Idx HG A Y0 _ _).
   + exact (narrow_firstE P (hK ka) Y q Y0 Sl En ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite <-R;lia)).
   + change (hdd true) with 0%nat. lia.
Qed.
