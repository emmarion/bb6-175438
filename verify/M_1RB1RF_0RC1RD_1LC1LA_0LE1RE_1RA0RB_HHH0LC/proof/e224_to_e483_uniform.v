(* 17 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_d1_level2 b2_to_e25_far2 b2_to_r6_sym c0_to_c0_closure c2_to_c9_glue c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret
 d31_to_e16_pi d40_to_r20_jumpc e106_to_e194_cut e126_to_e402_gate e12_to_e17_bval e17_to_f74_low e184_to_e227_upper e196_to_e205_collision
 e197_bounds_to_dash e197_to_e213_contact e208_to_e371_end e213_to_e220_choice e213_to_e221_partial e222_to_e364_carry e26_to_e485_digits
 e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e33_to_e36_yz e354_to_e484_width e38_to_e579_speed e39_to_e365_tight e39_to_w08_pow
 e54_to_e121_law e74_to_e196_spill e84_to_zq_form e89_to_e701_range e90_dig_to_inv e93_to_e612_life m1_to_m2_reent s_collision_to_shed.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e224_merge.
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e190_merge lin3e213_contact lin3e212_merge lin3e92_inv lin3e9_unit lin3e9_inv lin3e222_child
 lin3e223_place lin3e223_lower lin3e223_cycle lin3e223_eight Znumtheory Zpow_facts lin3e224_rear lin3e224_class lin3e224_margin lin3e224_guard
 lin3e17_valb lin3e224_cross.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition highState ka l Xs X y r rho m :=
 scene (evenF (qHigh ka)) rho (ls (ls l (btoks Xs)) (btoks [X])) (N.to_nat m) (y-4) r.
Theorem upper_merge ka l Xs s n g y r :
 3<=ka -> (s<=2*LpN (above ka))%N -> 4100<=y ->
 let d:=(Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) s))%Z in
 upperOK ka d ->
 exists rho m, highPaid ka d rho m /\
 ascent ka l Xs s n g (nextRear ka y r) -[tm]->+
 highState ka l Xs (bigToken s n) y r rho m.
Proof.
 intros K T Y d A. unfold d in A |- *. rewrite upperSize in T,A |- *.
 set (G:=N.of_nat (afterChild ka g)).
 replace (Z.of_nat (afterChild ka g)) with (Z.of_N G) in A |- * by (unfold G;lia).
 destruct (upper_cross ka s n G K T A) as (s1 & n1 & rho & m & (_ & _ & X) & M & H).
 exists rho,m. split;[exact H|].
 set (L:=ls l (btoks Xs)).
 specialize (X L (trainS (upperP ka) (N.of_nat y) r)).
 destruct (lin3e17_valb.mergeB_ok _ _ _ _ _ _ _ _ (N.of_nat y)
    (ls L (btoks [bigToken s n])) r M ltac:(clear - Y;lia)) as (_ & _ & Run).
 replace (N.to_nat (N.of_nat y-4)) with (y-4) in Run by lia.
 assert (E:N.to_nat (bigSix ka)=6*Lp (upperP ka)).
 { unfold bigSix. rewrite lin3e0_fastphi.LpF_eq,LpN_eq. lia. }
 cbn [trailR] in X. rewrite E in X.
 unfold G in X. rewrite Nat2N.id,lin3d31_orbit.phiO_N in X.
 unfold ascent,nextRear. rewrite upperSize.
 exact (evstep_progress_trans _ _ _ _ X Run).
Qed.
Local Opaque lin3e224_balance.upperBalance newGap afterChild bOf remT lin3e33_lean.T4.
Theorem second_merge ka i t s m u v l Xs y r :
 3<=ka -> gates ka i t -> gates ka (i+8) (S (S t)) ->
 margin ka i t -> largeExp ka i t ->
 carryData ka i t s m -> carryData ka (i+8) (S (S t)) u v -> 4100<=y ->
 let d:=balanced ka (remT ka i (2+t)) in let g:=newGap ka (i+8) (S (S t)) s m in
 upperOK ka d /\
 exists rho a, highPaid ka d rho a /\
 ascent ka l Xs u v g (nextRear ka y r) -[tm]->+
 highState ka l Xs (bigToken u v) y r rho a.
Proof.
 intros K H J B L C D Y d g.
 pose proof (countdown_balance _ _ _ _ _ _ _ _ _ K H J C D) as E.
 rewrite (cycle_shift ka i t K H) in E. change (Z.of_nat (afterChild ka g)-Z.of_N (bOf (above ka) u)=d)%Z in E.
 pose proof (upper_guard ka i t K H B L) as A.
 split;[exact A|]. rewrite <-E.
 exact (upper_merge ka l Xs u v g y r K (proj1 D) Y
  (eq_ind_r (upperOK ka) A E)).
Qed.
End lin3e224_merge.

Module lin3e225_packet.
Import lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3r13_psi lin3e17_any lin3e15_psi lin3s7_blk lin3r19_jump lin3e190_merge lin3e213_contact
 lin3e38_lvk lin3e213_train lin3e20_zone lin3e213_pair lin3e203_parent lin3e216_five lin3e218_return lin3e220_boundary lin3e221_loop lin3e223_place
 lin3e224_cross lin3e196_short lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma gap_for_stop n y :
 (p4 (depth n)<=3*Z.of_nat y)%Z -> 12*qHigh (level n)+4<=y.
Proof.
 intro Y. assert (A:qHigh (level n)<=4*depth n).
 { unfold qHigh,upperP,Pnx,depth,height,level,sizeM,PEof. lia. }
 assert (B:10<=depth n) by (unfold depth,sizeV;lia).
 pose proof (lin3e38_lvk.p4_lin (depth n-1) ltac:(lia)) as Z0. rewrite <-p4_eq in Z0.
 replace (depth n) with (S (depth n-1)) in Y by lia. rewrite fourS in Y. lia.
Qed.
Theorem stop_packet q rho m g d B :
 (1<=q)%nat -> 12*q<=g -> (12*Z.of_nat q<=value q d)%Z ->
 (rho<=maxSN (evenF q))%N -> debt q rho g=d ->
 mass (evenF q) rho m g=B ->
 exists X t h, lin3e196_short.stopped q (value q d) B X t h /\
 forall l r, scene (evenF q) rho l m g r -[tm]->* packet KE [] X l t h r.
Proof.
 intros Q G U J D M.
 assert (A:(rho<LpN q)%N) by (change (rho<=LpN q-1)%N in J;pose proof (LpN_pos q);lia).
 set (W:=blkN q rho).
 assert (L:length W=q) by apply blkN_length.
 assert (I:idx W=rho) by (unfold idx,W;rewrite valW_blkN by exact A;lia).
 assert (Pos:(1<=rho)%N).
 { destruct (N.eq_dec rho 0) as [Eq|Ne];[|lia]. clear - Eq J U D Q. rewrite Eq in J,D.
   pose proof (used_psi (evenF q) 0 0 (or_introl eq_refl) J (N.le_refl _)) as Z0.
   rewrite N.sub_diag in Z0. pose proof (base_range q). unfold value in U. unfold debt in D. lia. }
 destruct (identify [] q tE W eq_refl (blk_okG _ _ A) L ltac:(lia)
   (or_introl eq_refl)) as (_ & _ & C & P).
 change (phiFN (evenF q) (idx W)=((2::[])++dg W++[0],tE)) in C.
 change (psi (evenF q) (idx W)=(Ew W+bias [] q tE)%Z) in P.
 rewrite I in C,P.
 pose proof (used_psi (evenF q) rho rho (or_introl eq_refl) J (N.le_refl _)) as R.
 rewrite N.sub_diag in R.
 assert (E:(Ew W-Z.of_nat g=value q d)%Z) by (unfold debt in D;unfold value,base;lia).
 assert (H:data KE [] q (value q d) B W m g).
 { split;[intro Z0;rewrite Z0 in L;cbn in L;lia|]. split;[reflexivity|].
   split;[exact L|]. split;[unfold room;rewrite L;lia|]. split;[exact E|].
   unfold mass,cellsFN in M. rewrite C in M. exact M. }
 destruct (stop_at _ _ _ _ _ _ H ltac:(lia)) as (X & t & h & S1 & Run).
 exists X,t,h. split;[exact S1|]. intros l r. unfold scene. rewrite C. exact (Run l r).
Qed.
End lin3e225_packet.

Module lin3e225_born.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e190_merge lin3e213_contact lin3e13_turn lin3e220_boundary lin3m2_ahalf
 lin3e16_child lin3e196_short lin3e196_born lin3c2_coll lin3c2_phi lin3c9_glue lin3t_lang lin3e225_packet lin3d31_child.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition collisionData q d B p A t c :=
 exists W h b L, lin3e196_short.stopped q (value q d) B W t h /\
 birth_cost p c /\ c<=4 /\
 lin3s_frame.psweep [3] (enc (dg W ++ [0]))=Some (2::b::L) /\
 A=c7toks (keyE h) b++L /\ Forall (le 2) A.
Definition childAt p A t g l r :=
 cfgR (ls l (A++[0;3+t])) 2 (enc (phiO p (2*Lp p-2))) ([S0]^^g *> r).
Definition obstruction p g r := WOv (S p) *> [S0]^^g *> r.
Theorem birth_free q d B p rho m y :
 1<=q -> 1<=p -> 12*q<=y -> (12*Z.of_nat q<=value q d)%Z ->
 (rho<=maxSN (evenF q))%N -> debt q rho y=d ->
 mass (evenF q) rho m y=B ->
 exists A t c, collisionData q d B p A t c /\
 forall l g r, 4<=g ->
 scene (evenF q) rho l m y (obstruction p g r) -[tm]->+
 childAt p A t (g-c) l r.
Proof.
 intros Q P Y U J D M.
 destruct (stop_packet _ _ _ _ _ _ Q Y U J D M) as (W & t & h & S0' & R).
 pose proof S0' as (_ & _ & N & _ & _ & H).
 destruct (born _ P) as (c & E & F).
 destruct (freeze_ok W N 3 []) as (b & L & Z0).
 exists (c7toks (keyE h) b++L),t,c. split.
 - exists W,h,b,L. split;[exact S0'|]. split;[exact E|].
   split;[exact F|]. split;[exact Z0|]. split;[reflexivity|].
   pose proof (proj1 (psweep_eqv _ _ (le_n _) [3] (2::b::L) ltac:(repeat constructor) Z0)) as T.
   inversion T; subst. match goal with R0:Forall _ (b::L) |- _ => inversion R0;subst end.
   destruct h as [|[|[|h]]]; cbn [keyE c7toks];repeat (apply Forall_cons;[lia|]);assumption.
 - intros l g r G. eapply evstep_progress_trans;[exact (R l _)|].
   unfold birth_cost in E. rewrite (Vpl_head _ P) in E.
   pose proof (lin3c2_coll7 (keyE h) l t _ _ _ _ _ _ _ _ ([S0]^^(g-c) *> r) Z0 E) as C.
   rewrite frozen_ls',keyE_T,keyE_g in C by lia.
   unfold obstruction,childAt. rewrite WOv_D7,(Vpl_head _ P),<-app_assoc.
   replace g with (c+(g-c)) at 1 by lia. rewrite zeros_split. exact C.
Qed.
End lin3e225_born.

Module lin3e225_short.
Import lin3b1_jump lin3r13_psi lin3r19_jump lin3e190_merge lin3e213_contact lin3e213_train lin3e20_zone lin3e212_merge lin3e213_pair lin3e216_five
 lin3e217_train lin3e216_room lin3e218_return lin3e214_ceiling lin3e104_cst lin3e27_merge lin3e212_cost lin3e9_unit lin3e220_boundary lin3e221_loop
 lin3e223_place lin3e224_guard lin3e224_cross lin3e38_fin lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition upperDebt ka d y :=
 lin3e212_merge.debit (upperP ka) d+4-Z.of_nat y.
Lemma high_eq ka : qHigh ka=PEof (upperP ka).
Proof. unfold qHigh,PEof. lia. Qed.
Lemma far_scales n :
 (depth n+5<=qHigh (level n))%nat.
Proof.
 destruct (older_sizes n) as (H & _). unfold depth,height in *.
 destruct (ranges (S (S n)+2) ltac:(lia)) as (_ & _ & X). unfold qHigh,level,upperP,Pnx,sizeM,PEof in *. lia.
Qed.
Lemma higher_short n d y :
 let ka:=level n in let q:=qHigh ka in
 upperOK ka d -> (4<=y)%nat -> Z.of_nat y<=120*p4 (depth n) ->
 let D:=upperDebt ka d y in
 p4 q<=2*D /\ 2*D<3*p4 q.
Proof.
 intros ka q (_ & L & B & _) Y U D.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 assert (S1:SzOK (upperP ka)) by exact (szPL ka 1 K).
 assert (P:0<=d) by (unfold lo2K in L;lia).
 pose proof (merge_floor _ S1 d P) as A.
 pose proof (ceiling _ S1 d ltac:(unfold upperP,Pnx;lia)
   ltac:(unfold D02K in B;lia)) as C.
 pose proof (far_scales n) as F. fold ka q in F.
 replace (depth n+5)%nat with (S (S (S (S (S (depth n)))))) in F by lia.
 pose proof (compare_p4 _ _ F) as T. rewrite !fourS in T.
 pose proof (four_pos (depth n)).
 unfold D,upperDebt,lin3e212_merge.debit,q. unfold q in T.
 rewrite high_eq in T |- *. rewrite !p4_eq in T,U,H |- *. clear - T U H A C Y. rewrite p4_eq in T. lia.
Qed.
Definition upperMass ka d y :=
 let P:=upperP ka in
 Z.to_nat (d+OGc (S P) (KR P) true-PEc (S P) (KR P) true-7+Z.of_nat y).
Lemma high_values ka d y rho m :
 highPaid ka d rho m -> (4<=y)%nat ->
 let q:=qHigh ka in let F:=evenF q in
 (rho<=maxSN F)%N /\
 debt q rho (y-4)=upperDebt ka d y /\
 mass F rho (N.to_nat m) (y-4)=upperMass ka d y.
Proof.
 intros (I & D & O) Y q F.
 assert (J:(rho<=maxSN F)%N) by (change (rho<=LpN (qHigh ka)-1)%N;lia).
 split;[exact J|].
 unfold demand in D. rewrite <- high_eq in D.
 split.
 - unfold debt,upperDebt,q,evenF. lia.
 - pose proof (used_psi F rho rho (or_introl eq_refl) J (N.le_refl _)) as E.
   rewrite N.sub_diag in E. unfold lin3e212_merge.debit in D.
   rewrite <- high_eq in D. fold (evenF (qHigh ka)) in D. fold q F in D.
   unfold mass,upperMass. cbv zeta.
   replace ((128*4^Z.of_nat (upperP ka)+1)*d)
     with (128*4^Z.of_nat (upperP ka)*d+d) in O
     by (rewrite Z.mul_add_distr_r,Z.mul_1_l;reflexivity).
   unfold psi in E,D. clear - Y E D O. lia.
Qed.
End lin3e225_short.

Module lin3e225_contact.
Import lin3r_rules lin3r_round lin3e213_contact lin3e213_train lin3e218_return lin3e9_inv lin3e220_boundary lin3e221_loop lin3e224_guard
 lin3e224_cross lin3e224_merge lin3e225_short lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition highLeft l Xs X := ls (ls l (btoks Xs)) (btoks [X]).
Definition highContact ka d y l Xs X r :=
 point (qHigh ka) (upperDebt ka d y) (upperMass ka d y) (highLeft l Xs X) r.
Theorem high_contact n d y rho m l Xs X r :
 let ka:=level n in let q:=qHigh ka in
 let D:=upperDebt ka d y in let B:=upperMass ka d y in
 upperOK ka d -> highPaid ka d rho m ->
 4<=y -> (Z.of_nat y<=120*p4 (depth n))%Z ->
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\
 ready q D B /\
 highState ka l Xs X y r rho m -[tm]->* highContact ka d y l Xs X r.
Proof.
 intros ka q D B A H Y L.
 pose proof (higher_short n d y A Y L) as R. fold ka q D in R.
 destruct (high_values _ _ _ _ _ H Y) as (J & E & M).
 fold q D B in J,E,M.
 pose proof (signed_contact q rho (N.to_nat m) (y-4) 0 (highLeft l Xs X) r J) as P.
 cbv zeta in P. rewrite E,M in P.
 destruct P as (Run & V).
 destruct (select_contact _ _ _ _ _ _ _ V) as (_ & _ & _ & U).
 pose proof (four_pos q).
 split;[exact R|]. split;[apply U;clear - R H0;lia|exact Run].
Qed.
End lin3e225_contact.

Module lin3e225_resume.
Import lin3e51_wake lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e17_any lin3s7_blk lin3e213_contact lin3d31_child
 lin3d25_comp lin3d27_death lin3e79_room lin3e225_born lin3d31_death lin3e197_dash lin3e204_digits lin3w_episodes lin3d0_closure.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition afterReturn p l t W g r :=
 cfgR l (3+t) (enc (2::dg W))
  ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> [S0]^^g *> r)).
Definition chargeChild p c := (Z.of_nat c+Uout p+Kd p)%Z.
Lemma restore W : lin3d23_casc.wfold (lin3k_phi.stk (1::dg W)) [Tp]=enc (2::dg W).
Proof.
 unfold lin3d23_casc.wfold. change (fw (lin3k_phi.stk (1::dg W)) [Tp]=enc (2::dg W)).
 erewrite fw_walk by (apply walk_stk;[discriminate|reflexivity]).
 cbn [tl0 inc_head]. rewrite app_nil_r. reflexivity.
Qed.
End lin3e225_resume.

Module lin3e225_path.
Import lin3e51_wake lin3r_rules lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e17_any lin3e213_contact lin3e38_lvk lin3e213_train lin3e20_zone
 lin3e203_parent lin3e218_return lin3e221_loop lin3e223_place lin3e224_guard lin3e224_cross lin3e224_merge lin3e225_short lin3e225_contact
 lin3e225_packet lin3e225_born lin3d31_death lin3d0_closure lin3e225_resume lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition childP n := S (depth n).
Lemma funded n g : (196*p4 (depth n)<=Z.of_nat g)%Z ->
 4<=g /\ (10*Z.of_N (LpN (childP n))<=Z.of_nat g)%Z.
Proof.
 intro Y. pose proof (four_pos (depth n)).
 pose proof (lin3e17_law.LpN_Z (childP n)) as D.
 unfold childP in D |- *. rewrite <-p4_eq,!fourS in D. lia.
Qed.
Definition highReturn p l m W h r :=
 cfgR l m (enc (2::dg W)) ([S0]^^(6*Lp p) *> trainR (dts p) (DdE *> [S0]^^h *> r)).
End lin3e225_path.

Module lin3e226_descent.
Import List Arith NArith ZArith Lia Individual62 ES_v3 lin3r_rules lin3r_round lin3t_round lin3k_phi lin3w_wipe lin3e17_any lin3e82_word
 lin3e107_cfold lin3e136_gap lin3e136_d1 lin3e197_span lin3e90_inv lin3e38_lvk lin3e121_law lin3e213_train lin3e216_room lin3e226_train lin3e93_sweep
 ListNotations.
Local Open Scope nat_scope.
Lemma train_floor q p V : spanOK q p V ->
 (12*Z.of_nat (trainExit q p) <= trainResult q p V)%Z.
Proof.
 intros (P & (Q & L) & T & B).
 pose proof (lin3e38_lvk.p4_lin p ltac:(lia)) as F. rewrite <-p4_eq in F.
 pose proof (p4_Lp p) as X. rewrite fourS in X.
 pose proof (compare_p4 (S (S (S (S p)))) q ltac:(lia)) as A. rewrite !fourS in A.
 set (c:=(12*Z.of_nat (trainExit q p))%Z).
 assert (I:(p4 p+c<=trainInput q p V)%Z) by (unfold trainInput,c,trainExit;lia).
 rewrite p4_eq in I.
 destruct (AnyE_dts2 p _ 0%N c ltac:(reflexivity || lia) ltac:(unfold c;lia) I) as (_ & Z & _).
 unfold trainResult. unfold c in *. lia.
Qed.
Definition exitCost e E := (E + p4 (S e) + 8*Z.of_nat (Lp (e-1)) + 8)%Z.
Definition exitToken e E X n :=
 (Z.of_nat (n + cl K1 [0%nat] X) + E + p4 (S e) - 4*Z.of_nat e - 4)%Z.
Theorem train_descent e E X g :
 5<=e -> length X=e -> Ew X=E ->
 (12*Z.of_nat e<=E)%Z -> (32*p4 e<=Z.of_nat g)%Z ->
 forall l n r, exists y b,
 cfgR l n (regP [0] X) (tc t1 *> [S0]^^g *> r) -[tm]->+
    lin3w_wipe.CHr l [2;y] [Tp] (lin3e197_span.behind e b r) /\
 Z.of_nat y = exitToken e E X n /\ (p4 e<=Z.of_nat y)%Z /\
 Z.of_nat b=(Z.of_nat g-exitCost e E)%Z /\ (16*p4 e<=Z.of_nat b)%Z.
Proof.
 intros Q L V F H l n r.
 pose proof (Ew_ub X) as U. rewrite L,V,<-p4_eq,fourS in U.
 pose proof (lin3e38_lvk.p4_lin e Q) as P. rewrite <-p4_eq in P.
 pose proof (p4_Lp (e-1)) as A. replace (S (e-1)) with e in A by lia.
 assert (M:(16*p4 e<=Z.of_nat g-exitCost e E)%Z) by (unfold exitCost;rewrite fourS;lia).
 set (I:=(E-Z.of_nat g)%Z).
 assert (T : Rep (K1,[0],e,I) X (N.of_nat g)).
 { split; [intro J; rewrite J in L; cbn in L; lia|].
   split; [exact L|]. split; [reflexivity|]. unfold Eh,I. cbn [hv]. lia. }
 unfold exitCost in M.
 destruct (lin3e136_d1.death_1 0 e _ _ _ ltac:(lia) T ltac:(unfold I;lia) ltac:(lia)
   ltac:(unfold gdead,I;lia) l n r) as (y & R & C).
 rewrite Nat2N.id in R.
 exists y,(Z.to_nat (gdead e I)). split.
 - replace (6*Lp (e-1)+2) with (2+6*Lp (e-1)) in R by lia. exact R.
 - unfold exitToken,I,exitCost,gdead in *. rewrite fourS in *. lia.
Qed.
End lin3e226_descent.

Module lin3e226_space.
Import lin3e213_contact lin3e38_lvk lin3e20_zone lin3e213_pair lin3e203_parent lin3e216_five lin3e217_train lin3e218_return lin3e221_loop
 lin3e223_place lin3e224_cross lin3e225_short lin3e225_path lin3e226_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition exitSize n := trainExit (qHigh (level n)) (childP n).
Lemma exit_scale n :
 10<=childP n /\ childP n+4<=qHigh (level n)<=2*depth n+4 /\
 depth n<=exitSize n<=3*depth n+7.
Proof.
 pose proof (far_scales n) as L.
 destruct (older_sizes n) as (T & _).
 destruct (ranges (S (S n)+2) ltac:(lia)) as (_ & _ & X).
 unfold exitSize,trainExit,childP,qHigh,level,upperP,Pnx,depth,height,sizeM,PEof in *.
 unfold sizeV in *. lia.
Qed.
Lemma parent_range n D :
 let q:=qHigh (level n) in (p4 q<=2*D /\ 2*D<3*p4 q)%Z ->
 spanOK q (childP n) (value q D).
Proof.
 intros q B.
 destruct (exit_scale n) as (A & H & _). fold q in H.
 pose proof (lin3e38_lvk.p4_lin q ltac:(lia)) as F. rewrite <-p4_eq in F.
 pose proof (base_range q).
 unfold spanOK,value,childP in *. lia.
Qed.
End lin3e226_space.

Module lin3e227_room.
Import lin3e213_train lin3e35_kap lin3e20_zone lin3e214_end lin3e216_room lin3e221_loop lin3e38_sz lin3e223_place lin3e224_cross lin3e38_fin
 lin3e226_train lin3e226_space lin3e42_fast lin3e42_e3 lin3e34_tr lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma large_B0 P M G : RegA P -> 4*M<=4^Z.of_nat P ->
 2048*(p4 P*p4 P)<=Z.of_N G -> B0of P M<=Z.of_N G.
Proof.
 intros A B F. rewrite p4_eq in F.
 pose proof (proj1 A) as H.
 pose proof (A_big _ H) as Q. pose proof (L_A _ H) as L.
 set (a:=4^Z.of_nat P) in *.
 pose proof (pos_room P M (Z.to_N (1024*(a*a))) A B
    ltac:(fold a;rewrite Z2N.id by nia;lia)) as E.
 rewrite Z2N.id in E by nia.
 unfold B0of. rewrite (KR_R _ H),(UoN_R _ H),(KdC_R _ H). nia.
Qed.
Lemma stack_room n y :
 p4 (exitSize n)<=Z.of_nat y ->
 B0of (upperP (level n)) (M2K (level n))<=Z.of_N (N.of_nat (y-2)).
Proof.
 intro Y. set (ka:=level n) in *.
 assert (K:(3<=ka)%nat) by (unfold ka,level;lia).
 apply large_B0.
 - exact (regA_PL ka 1 K).
 - unfold M2K,upperP. pose proof (Z.div_mod (4^Z.of_nat (Pnx (PK ka)) -
       (12*Z.of_nat (Pnx (PK ka))+16)) 4 ltac:(lia)).
   pose proof (Z.mod_pos_bound (4^Z.of_nat (Pnx (PK ka)) -
       (12*Z.of_nat (Pnx (PK ka))+16)) 4 ltac:(lia)). lia.
 - set (P:=upperP ka).
   assert (Q:(S (S (S (S (S (S (P+P))))))<=exitSize n)%nat).
   { unfold exitSize,trainExit,qHigh,P,ka. lia. }
   pose proof (compare_p4 _ _ Q) as H.
   rewrite !fourS,p4plus in H.
   pose proof (four_pos P). nia.
Qed.
End lin3e227_room.

Module lin3e227_start.
Import lin3c3_marker lin3e226_space lin3e227_upper.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition tailAt n b r := mk6 *> lin3e197_span.behind (exitSize n) b r.
Definition zStart ka y := zone ka (startL (N.of_nat (y-2))).
End lin3e227_start.

Module lin3e230_cost.
Import lin3e35_cst lin3e213_train lin3e214_end lin3e216_room lin3e9_unit lin3e27_law lin3e221_loop lin3e223_place lin3e224_cross lin3e225_path
 lin3e226_train lin3e226_space lin3e42_fast lin3e34_tr lin3e227_room lin3e227_upper lin3e39_sz lin3e35_hcr lin3e30_e2c lin3e36_deb lin3e19_cert
 lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition thirdGap (P:nat) (gf:N) :=
 Z.of_N gf-Z.of_nat (debc (2*P+3))-U16' P.
Lemma cost_child P : RegA P ->
 debB (2*P+3)=true /\ 0<=U16' P /\
 Z.of_nat (debc (2*P+3))+U16' P<=1024*(p4 P*p4 P).
Proof.
 intros (R & C & _).
 split;[apply debB_all;lia|]. split;[rewrite U16'_fast;apply hu16c_gen;lia|].
 rewrite (ccU_R _ R C), p4_eq.
 pose proof (pow4_L (2*P+3)) as H.
 replace (Z.of_nat (S (2*P+3))) with (Z.of_nat P+Z.of_nat P+4) in H by lia.
 rewrite !Z.pow_add_r in H by lia. change (4^4) with 256 in H. nia.
Qed.
Lemma cost_merge P b : RegA P -> 4*b<=4^Z.of_nat P ->
 KR P + tollL P + 8 + MRof P b<=2048*(p4 P*p4 P).
Proof.
 intros R B. set (S0':=2048*(p4 P*p4 P)).
 pose proof (four_pos P) as Pos. assert (A:0<=S0') by (unfold S0';nia).
 pose proof (large_B0 P b (Z.to_N S0') R B ltac:(rewrite Z2N.id by lia;exact (Z.le_refl _))) as H.
 rewrite Z2N.id in H by exact A. unfold B0of in H. fold (tollL P) in H. lia.
Qed.
Lemma exit_reserve n y :
 p4 (exitSize n)<=Z.of_nat y ->
 let P:=upperP (level n) in 2*(2+3072*(p4 P*p4 P))<=Z.of_nat y.
Proof.
 intros Y P.
 assert (Q:(S (S (S (S (S (S (S (P+P)))))))<=exitSize n)%nat).
 { unfold exitSize,trainExit,qHigh,P,childP. lia. }
 pose proof (compare_p4 _ _ Q) as H.
 rewrite !fourS,p4plus in H. pose proof (four_pos P). nia.
Qed.
End lin3e230_cost.

Module lin3e230_enter.
Import lin3e17_val lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b2_rle lin3e20_zone lin3e20_asc lin3e9_inv lin3m3_child lin3e20_carry lin3e27_law
 lin3d0_closure lin3e19_cert lin3e230_cost lin3e17_ret lin3e17_valb.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition upAt P l s n G r :=
 cfgR l (N.to_nat n) (enc (phiO (S P) (N.to_nat s))) (tc t1 *> [S0]^^(N.to_nat G) *> r).
Theorem enter_child P s n G Gs g gf Bs s1 n1 Ge rhoE nE ct s2 inc :
 1<=P -> Crosses P s n G Gs Bs s1 n1 Ge ->
 mergeB (S P) s1 n1 Ge (dtsN P)=Some (S (2*P+3),rhoE,nE) -> (4100<=g)%N ->
 childChk (2*P+3) rhoE (g-4) ct=Some (S (Pnx P),s2,4%nat,inc,debc (2*P+3)) ->
 (0<=thirdGap P gf)%Z -> (0<=U16' P)%Z ->
 forall l Rt, upAt P l s n G (denZ P [(Gs,Some g,Some gf)] Rt) -[tm]->+
 upAt (Pnx P) (ls l (btoks Bs)) s2 (inc+nE)%N (Z.to_N (thirdGap P gf)) (den Rt 0inf).
Proof.
 intros H (_ & _ & R) EM Hg HC Hy HU l Rt.
 pose proof (e20_carry (S P) s1 n1 Ge (dtsN P) (S (2*P+3)) rhoE nE (2*P+3) ct
   (S (Pnx P)) s2 4 inc (debc (2*P+3)) g (N.to_nat gf-debc (2*P+3)) (N.to_nat (Z.to_N (thirdGap P gf)))
   (ls l (btoks Bs)) (den Rt 0inf) EM Hg eq_refl HC) as A.
 assert (J:(Z.of_nat (debc (2*P+3))+U16' P<=Z.of_N gf)%Z) by (unfold thirdGap in Hy;lia).
 destruct A as (_ & _ & W).
 - change (Z.of_nat 4) with 4%Z. unfold U16' in HU,J. clear - HU J. lia.
 - change (Z.of_nat 4) with 4%Z. pose proof (Z2N.id _ Hy) as E.
   unfold thirdGap,U16' in *. clear - HU J E. lia.
 - unfold upAt,denZ. cbn [runsZ]. rewrite trailRuns_den,denA_some by exact H.
   unfold runsB. rewrite sRuns_den,lin3d40_bridge.den_cons1.
   replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia).
   replace (debc (2*P+3)+(N.to_nat gf-debc (2*P+3))) with (N.to_nat gf) in W by (clear - HU J;lia).
   eapply evstep_progress_trans;[apply R|exact W].
Qed.
End lin3e230_enter.

Module lin3e232_odd.
Import lin3r_rules lin3t_round lin3b1_jump lin3r13_psi lin3e190_merge lin3e191_boundary lin3e194_cut lin3e212_edge lin3e16_turn lin3e230_enter.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition shortOdd q s G := (psi (FO q tE) s-Z.of_N G-psi (FO q tE) 0)%Z.
Definition oddHit q j h D :=
 let F:=FO q t1 in
 (0<D)%Z /\ (1<=j<=maxSN F)%N /\ h<=3 /\ (N.of_nat h<usedFN F j 1)%N /\
 (Z.of_N (usedFN F j j)-Z.of_nat h=D)%Z.
Theorem stop_odd p s m G :
 let q:=S p in let F:=FO q t1 in let U:=offset F s (N.to_nat G) in
 (s<=2*LpN q)%N -> (Z.of_N G<psi (FO q tE) s)%Z ->
 let j:=stopAt F U in let h:=remGap F U in let B:=mass F s (N.to_nat m) (N.to_nat G) in
 oddHit q j h (shortOdd q s G) /\
 forall l r, upAt p l s m G r -[tm]->* scene F j l (B-(cellsFN F j+h)) h r.
Proof.
 intros q F U S0a L j h B.
 assert (T:(s<=maxSN F)%N) by exact S0a.
 assert (K:famOK F) by (right;reflexivity).
 assert (P:(0<shortOdd q s G)%Z).
 { unfold shortOdd. assert (N0:(psi (FO q tE) 0<=0)%Z) by (unfold psi;lia). lia. }
 assert (M:(U<=psi F (maxSN F))%Z).
 { pose proof (lin3e194_cut.increasing F s _ K (N.le_refl _) T). unfold U,offset. lia. }
 destruct (exact_stop F U K M) as (A & J & W).
 change (cutoff F j h U) in A. change (j=0 \/ (1<=j /\ N.of_nat h<usedFN F j 1))%N in W.
 change (Z.of_N (usedFN F j j)-Z.of_nat h=deficit F U)%Z in J.
 assert (D:deficit F U=shortOdd q s G).
 { unfold deficit,U,offset,F,shortOdd. rewrite !psi_t1. lia. }
 rewrite D in J.
 destruct W as [E|[W Y]].
 - rewrite E in J. unfold usedFN in J.
   rewrite N.sub_0_r in J. lia.
 - pose proof (proj1 A) as R. pose proof (single_limit F j K (conj W R)).
   assert (Small:h<=3) by lia. split;[exact (conj P (conj (conj W R) (conj Small (conj Y J))))|].
   intros l r. unfold upAt. rewrite lin3d31_orbit.phiO_N.
   exact (lin3e191_boundary.land F j h U s (N.to_nat m) (N.to_nat G) l r B K A T eq_refl eq_refl).
Qed.
End lin3e232_odd.

Module lin3e243_walk.
Import lin3r_rules lin3r_round lin3b1_jump lin3b2_rle lin3s3_ret lin3e9_unit lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone lin3e30_carry
 lin3e223_place lin3e230_enter.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem climb_walk P l Bs s m G r z X z' Rt :
 ge2 Bs -> (s<=2*LpN (S P))%N -> (Z.of_N G-Z.of_N (bOf (S P) s)=r)%Z ->
 AscV P (Z.of_N (bigToken s m)) r z X z' ->
 exists extra a Rr, ge2 extra /\ (2<=a)%N /\
 gapsR extra ([S0]^^(N.to_nat (a-2)) *> den Rr 0inf) =
   [S0]^^(N.to_nat (X-2)) *> denZ P z' Rt /\
 upAt P (ls l (btoks Bs)) s m G (denZ P z Rt) -[tm]->+ Walk l (extra++Bs) a Rr.
Proof.
 intros B T E A.
 destruct (A s m G T eq_refl ltac:(lia) Rt Bs) as
  (Gs & R1 & Xs & s1 & m1 & Ge & extra & a & Rr & Z0 & (H & _ & C) & Q & D).
 assert (J:ge2 (Xs++Bs)) by (apply Forall_app;auto).
 destruct (end_run l _ _ _ _ _ _ _ _ _ Q J) as (Run & F & Y).
 unfold ge2 in F. apply Forall_app in F.
 exists extra,a,Rr. split;[exact (proj1 F)|]. split;[exact Y|]. split;[exact D|].
 unfold upAt,denZ. rewrite Z0,trailRuns_den.
 unfold Arr in Run. rewrite btoks_app,ls_app3 in Run.
 exact (evstep_progress_trans _ _ _ _ (C _ _) Run).
Qed.
End lin3e243_walk.

Module lin3e360_pair.
Import Individual62 lin3r_rules lin3r_round lin3w_wipe lin3e35_kap lin3e36_res lin3e196_born lin3c3_marker lin3e205_turn lin3e38_lvk lin3e205_arrival
 lin3e205_pair lin3e208_value lin3e197_span lin3e226_descent lin3e356_width lin3e360_gap lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition offsetE ka i c :=
 (Z.of_nat (gap4 ka i (Z.to_nat (startCost ka)) c)-startCost ka)%Z.
Definition sentE ka i c :=
 (Z.of_nat (pair_width ka i) - offsetE ka i c + arriveV ka i +
    p4 (S (baseE ka)) - 4*Z.of_nat (baseE ka) - 7)%Z.
Definition leftE ka i c v :=
 (Z.of_nat v+offsetE ka i c-exitCost (baseE ka) (arriveV ka i))%Z.
Theorem early_descent ka i v :
 3<=ka -> S i<=i0K ka -> (64*p4 (baseE ka)<=Z.of_nat v)%Z ->
 exists c y b, birth_cost (P0K ka) c /\ c<=4 /\
 (Z.of_nat y=sentE ka i c /\ p4 (baseE ka)<=Z.of_nat y)%Z /\
 (Z.of_nat b=leftE ka i c v /\ 16*p4 (baseE ka)<=Z.of_nat b)%Z /\
 forall l r, input ka i v l r -[tm]->+
 lin3w_wipe.CHr l [2;y] [Tp] (lin3e197_span.behind (baseE ka) b (mk6 *> r)).
Proof.
 intros H J V.
 pose proof (proj1 (deep_gap ka i 0 v H J ltac:(lia) V)) as D.
 destruct (lin3e205_pair.pair ka i v H J D) as (c & X & n & B & C & L & E & Run).
 pose proof (proj2 (deep_gap ka i c v H J C V)) as Gap.
 pose proof (shift_gap ka i c v H J C D) as Shift. cbv zeta in Shift.
 pose proof (arrival_width _ _ _ _ _ _ Run) as A.
 pose proof (PZ ka H). pose proof (lZ ka H).
 pose proof (lin3e38_lvk.p4_lin (S (P0K ka)) ltac:(lia)) as F. rewrite <-p4_eq in F.
 pose proof (high_value ka i H J).
 pose proof (train_descent (baseE ka) (arriveV ka i) X (gap4 ka i v c)
   ltac:(unfold baseE;lia) L E ltac:(unfold baseE;lia) Gap) as T.
 destruct (T 0inf n 0inf) as (y & b & _ & Y & Lo & R & Low).
 exists c,y,b. split;[exact B|]. split;[exact C|].
 split;[split;[unfold sentE,offsetE;unfold exitToken in Y;lia|exact Lo]|].
 split;[split;[unfold leftE,offsetE;lia|exact Low]|].
 intros l r. eapply progress_trans;[exact (Run l r)|].
 destruct (T l n (mk6 *> r)) as (z & j & Path & Z & _ & K & _).
 replace y with z by lia. replace b with j by lia. exact Path.
Qed.
End lin3e360_pair.

Module lin3e483_uniform.
Import Individual62 lin3e35_kap lin3e360_pair lin3e9_unit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition early_amount ka i := sentE ka i (cQ (S (P0K ka))).
End lin3e483_uniform.
