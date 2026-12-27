(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import c0_to_c0_closure c3_to_d28_climb d28_to_d44_partial d40_to_r20_jumpc e12_to_e17_bval e17_to_e19_step e17_to_f74_low
 e22_aend_to_aend e239_to_e506_start e26_to_e485_digits e27_to_e28_merge e27_to_xv8_fall e28_to_e272_landing e30_to_e40_chk e343_to_e695_law
 e35_to_e702_cancel e38_to_e772_index e39_to_w08_pow e732_to_v12_mid e774_to_e775_short e774_to_xu8_good.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e775_end.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d28_dd lin3s7_blk lin3e15_psi lin3e17_word lin3e17_ddj lin3e22_climb lin3e22_aend.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_unit.KR.
Lemma variable_end p h hb u0 (n1:nat) g l rr L :
 (2<=h)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N -> NF u0 ->
 length ((u0++repCA (h-1))++[pB;pDp;pB])=L -> (L<=2*p+1)%nat ->
 (62<=N.of_nat n1)%N -> (4100<=g)%N ->
 let u:=u0++repCA (h-1) in
 NF u /\ (length u+3=L)%nat /\ okG (wEof hb u) /\
 cfgR l n1 (reg hb (u++[pB;pDp;pB])) (tc t1 *> [S0]^^2 *> Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+
 cfgR l (N.to_nat (N.of_nat n1+9)) (enc (fst (phiFN (FE (L+3) tE) (idx (wEof hb u)))))
       (tc tE *> [S0]^^(N.to_nat (g-4)) *> rr).
Proof.
 intros H S0 N0 Len Cap Big G u.
 assert (Lu:(length u+3=L)%nat) by (unfold u;rewrite length_app in Len;cbn [length] in Len;lia).
 assert (Hu:NF u) by (apply NF_app;split;[exact N0|apply NF_repCA]).
 assert (E:okG (wEof hb u)).
 { unfold u. replace (h-1)%nat with (S (h-2)) by lia. apply okG_wE;[exact N0|].
   unfold u in Lu. rewrite length_app,repCA_length in Lu.
   pose proof (LpN_ge (2*(h-2)+6)).
   pose proof (p4_le h (2*(h-2)+6)%nat ltac:(lia)). lia. }
 split;[exact Hu|]. split;[exact Lu|]. split;[exact E|].
 pose proof (e17_ddj_iter hb u g l (N.of_nat n1) rr Hu E Big G) as Path.
 rewrite Nat2N.id in Path. replace (length u+6)%nat with (L+3)%nat in Path by lia. exact Path.
Qed.
End lin3e775_end.

Module lin3e775_finish.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3d28_dd lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_word lin3e17_abs
 lin3e17_val lin3e17_ddj lin3e17_law lin3e22_climb lin3e22_aend lin3e28_merge lin3e774_residue lin3e774_switch lin3e775_short lin3e775_end
 lin3e775_bill.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Definition post q n v i m g l rr :=
 cfgR (ls l [2%nat;Z.to_nat v]) (N.to_nat m)
  (enc (fst (phiFN (FE (q+n+3) tE) i))) (tc tE *> [S0]^^(N.to_nat (g-4)) *> rr).
Definition live n hb w G c v l rr :=
 cfgR (ls l [2%nat;Z.to_nat v]) c (reg hb w)
    (tc t1 *> [S0]^^(N.to_nat G) *> trainR (map N.to_nat (dtsN n)) rr).
Theorem finish_child p h q n T hb Y w G c v :
 (2<=h<n)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N ->
 (2<=q)%nat -> (q+n<=2*p+1)%nat -> okG w -> length w=q -> (1<=idx w)%N ->
 (6<=G)%N -> aim w G=Y -> 0<=Y -> complete h n q (Z.to_N Y) ->
 Z.of_nat c+Z.of_N (cellsW w)+Z.of_N G+Z.of_nat (hdd hb)= -T-2*Z.of_nat q-6 ->
 exists i m,bill q n T hb Y i m /\ forall g l rr,(4100<=g)%N ->
 live n hb w G c v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g l rr.
Proof.
 intros H Size Big Cap K L I D A Pos [CL0 (u & Nu & Form)] B.
 assert (J:aim w G=Z.of_N (Z.to_N Y)) by (rewrite Z2N.id by lia;exact A).
 pose proof (absF_CL n q _ w G (Ev w) ltac:(lia) D J CL0) as Full. rewrite Form in Full.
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
End lin3e775_finish.

Module lin3e777_bill.
Import lin3r_rules lin3r_round lin3k_phi lin3d28_dd lin3s7_blk lin3e9_unit lin3e15_psi lin3e17_ddj lin3e17_law lin3e22_climb lin3e22_aend
 lin3e774_residue lin3e774_switch lin3e774_tail lin3e775_end lin3e775_bill lin3e775_finish.
Local Open Scope N_scope. Local Open Scope Z_scope.
Local Opaque KR.
Lemma shift_value q n Y : (2<=q)%nat ->
 evenValue q n false (Y+scale (S q))=evenValue q n true Y.
Proof.
 intro Q.
 assert (D:scale n*scale (S q)=64*scale (q+n-2)).
 { rewrite <-scale_add. replace (n+S q)%nat with (3+(q+n-2))%nat by lia.
   rewrite scale_add. reflexivity. }
 unfold evenValue,afterValue. change (Z.of_nat (hdd false)) with 1.
 change (Z.of_nat (hdd true)) with 0. nia.
Qed.
Theorem finish_switch p h q n T Y w G c v :
 (2<=h<n)%nat -> (4*N.of_nat (2*p+1)+7<=4^N.of_nat h)%N ->
 (2<=q)%nat -> (q+n<=2*p+1)%nat ->
 (6<=G)%N -> aim w G=Y -> through h q n w G ->
 Z.of_nat c+Z.of_N (cellsW w)+Z.of_N G= -T-2*Z.of_nat q-6 ->
 exists i m,bill q n T true Y i m /\ forall g l rr,(4100<=g)%N ->
 live n true w G c v l (Dd *> [S0]^^(N.to_nat g) *> rr) -[tm]->+ post q n v i m g l rr.
Proof.
 intros H Size Big Cap D A (u & W & Nu & Form & Kw & Len & Iw & V & Walk) B.
 subst W. set (W:=(u++repCA (h-1))++[pB;pDp;pB]) in *.
 destruct (Walk 0inf c 0inf) as (b & C & _).
 assert (Cost:Z.of_nat b+Z.of_N (cellsW W)+Z.of_nat (hdd false)=
    Z.of_N (qK (n-1))-T-2*Z.of_nat q-2).
 { rewrite absQ_G in C by lia. change (Z.of_nat (hdd false)) with 1. lia. }
 assert (Enough:(62<=N.of_nat b)%N).
 { pose proof (cellsW_le3 W) as U. rewrite Len in U. rewrite absQ_G in C by lia.
   pose proof (qK_ge (n-1)) as F. pose proof (p4_le h (n-1)%nat ltac:(lia)) as R.
   clear -U F R C Size H Cap. lia. }
 destruct (variable_end p h false u b 4100 0inf 0inf (q+n) (proj1 H) Size Nu Len Cap Enough ltac:(clear;lia))
   as (Nf & Lf & O & _).
 exists (idx (wEof false (u++repCA (h-1)))),(N.of_nat b+9)%N. split.
 - assert (V0:bill q n T false (Y+scale (S q)) (idx (wEof false (u++repCA (h-1)))) (N.of_nat b+9)).
   { refine (bill_exact q n T false _ (u++repCA (h-1)) (N.of_nat b) Nf Lf O _ _).
     - rewrite absT_G in V by lia. unfold aim in A. unfold afterValue.
       replace (Y+scale (S q)) with (Ev w+scale (S q)-Z.of_N (G-2)) by lia.
       exact V.
     - rewrite nat_N_Z. exact Cost. }
   unfold bill in V0. cbv zeta in V0. rewrite shift_value in V0 by lia. exact V0.
 - intros g l rr M.
   destruct (Walk (ls l [2%nat;Z.to_nat v]) c (Dd *> [S0]^^(N.to_nat g) *> rr))
      as (a & Price & Path).
   replace a with b in Path by lia.
   eapply evstep_progress_trans;[exact Path|].
   exact (proj2 (proj2 (proj2 (variable_end p h false u b g (ls l [2%nat;Z.to_nat v]) rr (q+n) (proj1 H) Size Nu Len Cap Enough M)))).
Qed.
End lin3e777_bill.

Module lin3v04_land.
Import lin3r20_jumpc lin3e15_psi lin3e17_ddj lin3e19_step lin3e22_aend lin3r14_win lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3d28_dd lin3s7_blk
 lin3e9_unit lin3e17_val lin3e19_can lin3e17_law lin3e775_bill lin3e775_finish lin3e774_residue lin3e17_abs lin3e22_climb lin3e28_crit lin3e28_cert
 lin3e28_merge lin3e772_res lin3e774_clock lin3e774_land lin3e774_tail lin3e774_path lin3e774_switch lin3e775_short lin3e775_fit lin3e774_ready
 lin3e775_end lin3e35_hcr.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR.
Local Notation p4 k := (4 ^ N.of_nat k)%N.
Local Notation p4_pos := lin3e19_can.p4_pos.
Local Notation p4_le := lin3e22_aend.p4_le.
Definition goodE p h x :=
 digits p h x /\ 0<=x /\
 slope p h (Z.to_N x) /\ slope p h (Z.to_N (x+scale (S (S p)))) /\
 entryOK (S p) (Z.to_N x).
Lemma entry_window p k0 jw (T0 dm:N) :
 (dm<p4 (S (S jw)))%N -> (T0 mod p4 (S (S jw))=p4 (S (S jw))-dm)%N ->
 mwin true p k0 jw dm=true -> (3*jw<=p)%nat ->
 slope p jw T0 /\ entryOK (S p) T0.
Proof.
 intros Hdm Mod HW Big. destruct (window_start _ _ _ _ _ _ Hdm Mod HW) as (Hk0 & Hkj & _ & Hsz & Hd4 & Hdx & Hwj & Ok).
 split;[|exact Ok]. split;[clear - Hk0 Hkj;lia|]. split;[exact Big|]. split;[|exact (conj Hd4 (conj Hdx Hwj))].
 exact (N.le_trans _ _ _ Hsz (N.pow_le_mono_r 4 (N.of_nat k0) (N.of_nat jw) ltac:(discriminate) ltac:(clear - Hkj;lia))).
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
   { exact (slope_later p h (S t) n M (Z.to_N T) _ A ltac:(lia) ltac:(lia) (pre_stage _ _ _ _ _ _ _ P E X D U L Y)). }
   assert (H:(Z.to_N T<p4 (S M))%N) by (apply N2Z.inj_lt;rewrite Z2N.id,p4_NZ by lia;exact U).
   pose proof (landF_gen _ _ (proj1 F) H (proj2 F)) as O. rewrite Z2N.id in O by lia.
   eexists. exact (landF_ok M T _ ltac:(lia) O).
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
 destruct (lower_tail p h x t n M _ (proj1 Good) (proj1 (proj2 Good)) (proj1 (proj2 (proj2 (proj2 Good)))) C E L Neg) as (Pos & CL0 & u & Nu & Form).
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
 { refine (narrow_later (S p) h x 1 p (S M) _ 1 X R ltac:(lia) ltac:(lia) ltac:(lia)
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
End lin3v04_land.

Module lin3v04_train.
Import lin3e15_psi lin3b1_jump lin3s7_blk lin3e9_unit lin3e9_inv lin3e17_val lin3e17_valb lin3e20_asc lin3e20_zone lin3e27_merge lin3e525_tick
 lin3e767_merge lin3e774_merge lin3e774_residue lin3e28_merge lin3e772_res lin3e774_clock lin3e774_switch lin3e774_train lin3e35_hcr lin3e772_bounds
 lin3e772_index lin3e773_drop lin3e773_lower lin3e773_retry lin3e702_origin lin3e702_cancel lin3e767_shift lin3e767_cross lin3e38_sz lin3e32_val
 lin3e35_kap lin3v04_land.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque KR lin3e570_row.rowIn.
Section Datum.
Variables (P:nat) (e:N) (k0 h:nat) (c:Z).
Hypothesis RS : RegSz P.
Hypothesis Small : (e<=100)%N.
Hypothesis Win : mwin true P k0 h
  (Z.to_N ((12*Z.of_nat P+16+4*c) mod 4^Z.of_nat (S (S h))))=true.
Let G:=(sixGap P-e)%N.
Lemma offset_windowB hb x :
 x mod mZ h=c ->
 mwin true P k0 h (Z.to_N ((offset P hb (KR P) x) mod 4^Z.of_nat (S (S h))))=true.
Proof.
 intros Mod.
 assert (A:mwin true P k0 h
   (Z.to_N ((offset P hb (KR P) c) mod 4^Z.of_nat (S (S h))))=true).
 { destruct hb.
   - unfold offset. rewrite (D0_R P RS). exact Win.
   - pose proof (window_size _ _ _ _ _ Win) as U.
     replace (offset P false (KR P) c)
     with (12*Z.of_nat P+16+4*c+(-4^Z.of_nat (P-h))*4^Z.of_nat (S (S h))).
     + rewrite Z.mod_add by (apply Z.pow_nonzero;lia). exact Win.
     + rewrite Z.mul_opp_l, <-Z.pow_add_r by (clear; lia).
       replace (Z.of_nat (P-h)+Z.of_nat (S (S h))) with (Z.of_nat (S (S P))) by (clear - U; lia).
       unfold offset. rewrite origin_shift. pose proof (D0_R P RS). clear - H;lia. }
 pose proof (Z.div_mod x (mZ h) ltac:(pose proof (mZ_pos h);lia)) as B.
 rewrite Mod in B.
 replace (offset P hb (KR P) x)
 with (offset P hb (KR P) c+(x/mZ h)*4^Z.of_nat (S (S h))).
 - rewrite Z.mod_add by (apply Z.pow_nonzero;(clear;lia)). exact A.
 - rewrite (Nat2Z.inj_succ (S h)),Z.pow_succ_r by lia. fold (mZ h).
   unfold offset. rewrite B at 2. ring.
Qed.
Lemma index_from_contactB x a b :
 contactData P x G a b ->
 Z.of_N (bOf (S P) a)=KR P-4*x+4-Z.of_N e.
Proof.
 intros (_ & _ & B & _).
 pose proof (ample P RS) as H. unfold G,sixGap in B. unfold sixGap in H.
 rewrite lin3e0_fastphi.LpF_eq in B,H. lia.
Qed.
Theorem merge_insideB x a b :
 x mod mZ h=c -> contactData P x G a b ->
 0<=x -> mergeRange P e x ->
 exists rho m,mergeB (S P) a b G (dtsN P)=Some (PEof P,rho,m) /\ costData P x rho m.
Proof.
 intros Mod C Pos Range.
 pose proof (index_from_contactB _ _ _ C) as J.
 destruct C as (Ha & Hg & B & U).
 set (hb:=(LpN (S P) <? a)%N).
 destruct (in_range P a x e RS Small Ha J Pos Range) as (R & L & Floor).
 fold hb in R,L,Floor.
 pose proof (hit_offset P a G (KR P) x R Hg B) as E.
 pose proof (offset_windowB hb x Mod) as W.
 rewrite <- (bank_offset P hb x RS) in L,Floor.
 assert (M:4-8*4^Z.of_nat P<offset P hb (KR P) x).
 { assert (1<=4^Z.of_nat P) by (apply (Z.pow_le_mono_r 4 0);(clear; lia)). (clear - G Hg L hb; lia). }
 destruct (signed_win true P k0 h a b G _ R Hg E M Floor W)
   as (q & rho & m & EM).
 assert (E0:(S P-1)%nat=P) by (clear - G Hg hb; lia).
 assert (EM':mergeB (S P) a b G (dtsN (S P-1))=Some (q,rho,m)) by (rewrite E0;exact EM).
 destruct (mergeG_bOf (S P) a b G q rho m (KR P) x EM' ltac:(rewrite E0;exact B) U)
   as (Eq & OG & PE). cbv zeta in OG,PE. rewrite E0 in OG,PE.
 replace (2*S P+2)%nat with (PEof P) in Eq by (unfold PEof;(clear;lia)). subst q.
 exists rho,m. split;[exact EM|]. fold hb in OG,PE.
 destruct hb;[exact (conj OG PE)|].
 pose proof (proj1 RS).
 rewrite same_OG in OG by lia. rewrite same_PE in PE by (clear - H;lia). exact (conj OG PE).
Qed.
Theorem lower_mergeB x a b G' :
 let X:=4^Z.of_nat P in
 x mod mZ h=c -> contactData P x G' a b ->
 (2<=a<=LpN (S P))%N ->
 8*X+4<chargeAt P x -> 15*chargeAt P x<=352*X ->
 exists rho m,mergeB (S P) a b G' (dtsN P)=Some (PEof P,rho,m) /\ costData P x rho m.
Proof.
 intros X Mod (Ha & Hg & B & U) J Min Max. unfold X in *.
 set (hb:=(LpN (S P) <? a)%N).
 assert (R:(1<=(if hb then a-LpN (S P)-1 else a-1)<LpN (S P))%N).
 { unfold hb. destruct (N.ltb_spec (LpN (S P)) a);(first [clear - H J; lia | clear - J; lia | lia]). }
 pose proof (hit_offset P a G' (KR P) x R Hg B) as E.
 pose proof (offset_windowB hb x Mod) as W.
 assert (Low:hb=false) by (apply N.ltb_ge;exact (proj2 J)).
 assert (M:4-8*4^Z.of_nat P<offset P hb (KR P) x).
 { rewrite bank_offset,Low by exact RS. unfold budgetAt. clear - Min;lia. }
 assert (Floor:15*offset P hb (KR P) x<=112*4^Z.of_nat P).
 { rewrite bank_offset,Low by exact RS. unfold budgetAt. lia. }
 destruct (signed_win true P k0 h a b G' _ R Hg E M Floor W)
   as (q & rho & m & EM).
 assert (E0:(S P-1)%nat=P) by (clear - Hg hb; lia).
 assert (EM':mergeB (S P) a b G' (dtsN (S P-1))=Some (q,rho,m)) by (rewrite E0;exact EM).
 destruct (mergeG_bOf (S P) a b G' q rho m (KR P) x EM' ltac:(rewrite E0;exact B) U)
   as (Eq & OG & PE). cbv zeta in OG,PE. rewrite E0 in OG,PE.
 replace (2*S P+2)%nat with (PEof P) in Eq by (unfold PEof;(clear;lia)). subst q.
 exists rho,m. split;[exact EM|]. fold hb in OG,PE.
 rewrite Low in OG,PE.
 pose proof (proj1 RS).
 rewrite same_OG in OG by (clear - H;lia). rewrite same_PE in PE by lia. exact (conj OG PE).
Qed.
Theorem retry_atB x a b :
 0<=x -> retryBand P x -> x mod mZ h=c ->
 contactData P x G a b ->
 exists j rho v, (j<=a)%N /\ (j=a \/ j=LpN (S P)) /\ (usedTo P a j+6<=G)%N /\
   mergeB (S P) j (3*(a-j)+b)%N (G-usedTo P a j)%N (dtsN P)=Some (PEof P,rho,v) /\ costData P x rho v.
Proof.
 intros Pos Price Mod C.
 assert (Now:forall i v,
   mergeB (S P) a b G (dtsN P)=Some (PEof P,i,v) /\ costData P x i v ->
   (a<=a)%N /\ (a=a \/ a=LpN (S P)) /\ (usedTo P a a+6<=G)%N /\
   mergeB (S P) a (3*(a-a)+b)%N (G-usedTo P a a)%N (dtsN P)=Some (PEof P,i,v) /\ costData P x i v).
 { intros i v M. rewrite stay,N.sub_0_r,N.sub_diag,N.mul_0_r,N.add_0_l.
   exact (conj (N.le_refl _) (conj (or_introl eq_refl) (conj (proj1 (proj2 C)) M))). }
 unfold retryBand in Price. cbv zeta in Price.
 destruct Price as [High|[Large Max]].
 - destruct (merge_insideB x a b Mod C Pos (or_introl High)) as (i & v & M).
   exists a,i,v. exact (Now _ _ M).
 - pose proof (index_from_contactB _ _ _ C) as B.
   pose proof (proj1 C) as Ha.
   assert (Min:8*4^Z.of_nat P+4<chargeAt P x) by (clear - Large Mod;lia).
   destruct (N.le_gt_cases a (LpN (S P))) as [J|J].
   + pose proof (low_two P a x e RS Small Ha B Max) as H.
     destruct (lower_mergeB x a b G Mod C (conj H J) Min Max) as (i & v & M).
     exists a,i,v. exact (Now _ _ M).
   + set (L:=LpN (S P)).
     pose proof (drop_room P a x e RS (conj J Ha) B Large) as H. fold L G in H.
     assert (E:(L<=a)%N) by (unfold L;(clear - J;lia)).
     pose proof (move_contact _ _ _ _ _ _ C E H) as R.
     assert (I:(2<=L<=LpN (S P))%N).
     { unfold L. rewrite LpN_S. pose proof (LpN_pos P). clear - G H H0 L;lia. }
     destruct (lower_mergeB x _ _ _ Mod R I Min Max) as (i & v & M).
     exists L,i,v. exact (conj E (conj (or_intror eq_refl) (conj H M))).
Qed.
Theorem retry_mergeB x s n Y gs Bs a b :
 0<=x -> retryBand P x -> x mod mZ h=c ->
 Crosses P s n Y gs Bs a b G -> contactData P x G a b ->
 exists j m H rho v,
   Crosses P s n Y gs Bs j m H /\
   mergeB (S P) j m H (dtsN P)=Some (PEof P,rho,v) /\ costData P x rho v.
Proof.
 intros Pos Price Mod Run C.
 destruct (retry_atB x a b Pos Price Mod C) as (j & i & v & J & _ & H & M).
 do 3 eexists. exists i,v. split;[|exact M].
 exact (move_cross _ _ _ _ _ _ _ _ _ j Run J (N.le_trans _ _ _ (N.le_add_r _ _) H)).
Qed.
Lemma middle_mergeB x a b :
 middle P x -> goodE P h (startT P x) ->
 contactData P x G a b ->
 exists i m,merges P a b G i m /\ costData P x i m.
Proof.
 intros [Lo Hi] Good C. pose proof RS as R.
 pose proof (index_from_contactB _ _ _ C) as J.
 destruct C as (Ha & Hg & B & U).
 assert (H:(LpN (S P)+1<a)%N).
 { destruct (N.le_gt_cases a (LpN (S P)+1)) as [A|A];[|exact A].
   pose proof (proj1 (bank_comparison _ _ _ _ R Ha J) A) as F. unfold edgeAt in F.
   pose proof (pow4_L P) as Q. rewrite Nat2Z.inj_succ,Z.pow_succ_r in Q by lia.
   pose proof (LpN_lin P). pose proof (proj1 R). unfold scale in Hi. lia. }
 set (r:=(a-LpN (S P)-1)%N).
 assert (I:(1<=r<LpN (S P))%N) by (unfold r;(clear - G H Ha Hg;lia)).
 set (w:=blkN (S P) r).
 assert (K:okG w) by (apply blk_okG;exact (proj2 I)).
 assert (L:length w=S P) by apply blkN_length.
 assert (X:idx w=r) by (apply idx_blkN;exact (proj2 I)).
 assert (Y:Ev w=Z.of_N (bOf (S P) a)+Cw (S P) true).
 { assert (T:(LpN (S P) <? a)%N=true) by (apply N.ltb_lt;lia).
   pose proof (entry_Ev (S P) a (Z.of_N (bOf (S P) a)) 0) as F.
   rewrite T in F. specialize (F (proj1 I) (proj2 I) ltac:(lia)). unfold w,r. clear - F G H Hg;lia. }
 assert (Z:aim w G=startT P x).
 { unfold aim,startT,scale. pose proof (D0_R P R) as Q.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r in Q by lia. unfold chargeAt. pose proof (LpN_pos P).
   unfold G,sixGap in *. rewrite lin3e0_fastphi.LpF_eq in *. pose proof (ample P R) as Am.
   unfold sixGap in Am. rewrite lin3e0_fastphi.LpF_eq in Am. clear - Am H Hg J Q Y w;lia. }
 destruct (proj1 (proj2 (proj2 Good))) as (Hh & Size & Sz & _).
 refine (finish_train P h a b G x w Hh Size Sz (conj Ha (conj Hg (conj B U))) K L ltac:(clear - G H Hg X r w;lia)
    ltac:(unfold r in *;(clear - G H Hg I X w;lia)) Y _).
 assert (C:clock P (startT P x) 0 P (aim w G)).
 { rewrite Z. apply first_clock. unfold startT. lia. }
 exact (run_clockE P _ _ Good P 0 (S P) w G C ltac:(clear;lia) ltac:(clear - G H Hg Hh Size;lia) K L ltac:(clear - G H Hg X r w;lia) Hg
    ltac:(pose proof (proj1 (proj2 Good));pose proof (scale_pos (S P));(clear - G H H0 H1 Hg Z w;lia))).
Qed.
Definition trainPriceB x :=
 0<=x /\ 15*chargeAt P x<=352*scale P /\
 (middle P x -> goodE P h (startT P x)).
Theorem train_mergeB x s n Y gs Bs a b :
 trainPriceB x -> x mod mZ h=c ->
 Crosses P s n Y gs Bs a b G -> contactData P x G a b ->
 exists j m H rho v, Crosses P s n Y gs Bs j m H /\
   merges P j m H rho v /\ costData P x rho v.
Proof.
 intros [Pos [Max Good]] M Run C.
 destruct (Z_le_gt_dec (15*chargeAt P x) (112*scale P)) as [Sm|Large].
 - destruct (merge_insideB x a b M C Pos (or_introl Sm)) as (i & v & EM & Cost).
   exists a,b,G,i,v. exact (conj Run (conj (raw_merge _ _ _ _ _ _ EM) Cost)).
 - destruct (Z_lt_ge_dec (chargeAt P x) (8*scale P+3*Z.of_nat P+12)) as [Low|High].
   + assert (U:middle P x) by (unfold middle;lia).
     destruct (middle_mergeB _ _ _ U (Good U) C) as (i & v & W).
     exists a,b,G,i,v. exact (conj Run W).
   + assert (B:retryBand P x) by (right;unfold scale in *;split;lia).
     destruct (retry_mergeB _ _ _ _ _ _ _ _ Pos B M Run C) as (j & m & H & i & v & W & EM & Cost).
     exists j,m,H,i,v. exact (conj W (conj (raw_merge _ _ _ _ _ _ EM) Cost)).
Qed.
End Datum.
End lin3v04_train.

Module lin3w45_switch.
Import lin3e15_psi lin3e17_val lin3e774_residue lin3e17_abs lin3e22_climb lin3e774_clock lin3e774_tail lin3e774_ready lin3e28_merge lin3v04_land
 lin3e774_switch.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Notation scale := lin3e774_residue.scale.
Local Opaque lin3e9_unit.KR.
Lemma switch_firstE p h w G :
 let Y:=aim w G+scale (S p) in
 digits p h (aim w G) -> (2<=h)%nat -> (h<p)%nat -> (3<=p)%nat -> 15*aim w G<8*scale p -> aim w G<0 ->
 okG w -> length w=p -> (1<=idx w)%N -> (6<=G)%N ->
 0<=Y -> slope p h (Z.to_N Y) -> entryOK (S p) (Z.to_N Y) -> 8*scale p<=15*Y -> Y+4<scale (S p) ->
 through h p p w G.
Proof.
 intros Y Dig H2 Hp P3 Fc Neg K Len I H Pos Sl En Lo Hi.
 pose proof (first_clock p (aim w G) Fc) as C.
 pose proof (far_enough _ _ _ _ _ _ Dig C ltac:(lia) Neg) as Gap.
 pose proof (proj1 Dig) as Size0.
 assert (Room:aim w G<= -(5*Z.of_nat p+8)) by (unfold marginSize in Gap;lia).
 destruct (switch_run p w G ltac:(lia) K Len I H Room) as (D & U & B & Jump).
 destruct (narrow_firstE p h Y p Pos Sl En ltac:(lia) P3 Lo Hi) as (CL0 & u & Nu & Form).
 destruct (top_ok p ltac:(lia)) as (Ok & LW & _ & IW).
 set (g:=(G-debit p w)%N) in *. set (W:=topWord p) in *.
 set (Yn:=Z.to_N Y) in *.
 assert (N0:(1<=p)%nat) by lia.
 assert (H6:(6<=g)%N) by (unfold g;lia).
 assert (A:Ev W-Z.of_N (g-2)=Z.of_N Yn) by (unfold Yn,Y;rewrite Z2N.id by lia;unfold aim in U;exact U).
 pose proof (absF_CLe p p Yn W g (Ev W) H6 A CL0) as Run.
 set (Zf:=ZF p p Yn) in *.
 assert (EvEq:absT (Ev W) g (dtsN p)=absT (Ev w+scale (S p)) G (dtsN p)).
 { destruct p as [|r];[lia|]. cbn [dtsN absT]. unfold aim in U. f_equal. lia. }
 pose proof (e17_absorb p W g _ _ _ false 0inf 0 0inf ltac:(lia) Ok LW IW Run)
   as (Kf & Lf & If0 & Vf & _).
 rewrite dtsN_length in Lf.
 exists u,Zf. split;[exact Nu|]. split;[exact Form|]. split;[exact Kf|].
 split;[exact Lf|]. split;[exact If0|]. split;[exact (eq_trans Vf EvEq)|].
 intros l c rr.
 destruct (e17_absorb p W g _ _ _ false l (3*N.to_nat (lowering p w)+c)%nat rr ltac:(lia) Ok LW IW Run)
    as (_ & _ & _ & _ & b & Cost & Path).
 exists b. split.
 - destruct p;[lia|]. cbn [dtsN absQ] in Cost |- *. unfold g in Cost. lia.
 - exact (evstep_trans _ _ _ _ (Jump l c _) Path).
Qed.
End lin3w45_switch.
