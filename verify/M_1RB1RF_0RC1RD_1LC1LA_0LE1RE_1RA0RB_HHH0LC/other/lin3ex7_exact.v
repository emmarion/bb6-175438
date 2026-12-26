From L3 Require lin3ex7_c_ex1_branch lin3ex7_c_w11_tests lin3ex7_c_w48_fast lin3ex7_c_w54_wfast lin3ex7_c_x52_kid lin3ex7_c_x54_level lin3ex7_c_x56_kid lin3ex7_c_x59_level lin3ex7_c_x61_kid lin3ex7_c_y03_gap lin3ex7_c_y03_kid lin3ex7_c_y03_level lin3ex7_c_y03_num lin3ex7_levels lin3ex7_pow lin3w08_pow lin3w48_fast lin3w48_pow lin3y03_level.
From Coq Require Import Arith List ZArith Lia.
From L3 Require Import lin3w48_fast.
Module P := lin3ex7_pow.
Module T := lin3ex7_c_w11_tests.
Module F := lin3ex7_c_w48_fast.
Module E := lin3ex7_c_w54_wfast.
Module N := lin3ex7_c_y03_num.
Module G := lin3ex7_c_y03_gap.
Module L := lin3ex7_c_y03_level.
Module K := lin3ex7_c_y03_kid.
Module L0 := lin3y03_level.
Local Open Scope Z_scope.
Section Exact.
Variables (S0:Z) (S1:(S0<=?1073741808)=true).
Definition wd (W:Z) : P.Width := {| P.wB:=Some W; P.wS:=S0; P.wS_ok:=S1 |}.
Definition ex : P.Width := {| P.wB:=None; P.wS:=S0; P.wS_ok:=S1 |}.
Definition Ev {A} (H:P.Width->A) : Prop := exists M,forall W,M<=W -> H (wd W)=H ex.
Lemma ev_c {A} (a:A) : Ev (fun _=>a). Proof. exists 0. reflexivity. Qed.
Lemma ev_app {A B} (H:P.Width->A->B) (a:P.Width->A) : (forall x,Ev (fun w=>H w x)) -> Ev a -> Ev (fun w=>H w (a w)).
Proof. intros H1 (M & E1). destruct (H1 (a ex)) as (M2 & E2). exists (Z.max M M2). intros W U. rewrite E1 by lia. apply E2. lia. Qed.
Lemma ev_1 {A B} (h:A->B) a : Ev a -> Ev (fun w=>h (a w)).
Proof. intros (M & E1). exists M. intros W U. rewrite E1 by exact U. reflexivity. Qed.
Lemma ev_2 {A B C} (h:A->B->C) a b : Ev a -> Ev b -> Ev (fun w=>h (a w) (b w)).
Proof. intros (M & E1) (M2 & E2). exists (Z.max M M2). intros W U. rewrite E1,E2 by lia. reflexivity. Qed.
Lemma ev_if {A} (b:P.Width->bool) (x y:P.Width->A) : Ev b -> Ev x -> Ev y -> Ev (fun w=>if b w then x w else y w).
Proof. intros (M & E1) (M2 & E2) (M3 & E3). exists (Z.max M (Z.max M2 M3)). intros W U. rewrite E1,E2,E3 by lia. reflexivity. Qed.
Lemma cut0 W c : Z.log2 c+1<=W -> lin3w48_pow.cutW W c=0. Proof. unfold lin3w48_pow.cutW. lia. Qed.
Lemma upW_id W f : Z.log2 (fst f)+1<=W -> lin3w48_pow.upW W f=f. Proof. intro H. unfold lin3w48_pow.upW. rewrite (cut0 _ _ H). reflexivity. Qed.
Lemma dnW_id W f : Z.log2 (fst f)+1<=W -> lin3w48_pow.dnW W f=f. Proof. intro H. unfold lin3w48_pow.dnW. rewrite (cut0 _ _ H). reflexivity. Qed.
Lemma powE_O f q : P.powE f (xO q)=P.mulF (P.powE f q) (P.powE f q).
Proof. unfold P.powE,lin3w08_pow.mulF. cbn [fst snd]. rewrite lin3w08_pow.pow_xO. f_equal. lia. Qed.
Lemma powE_I f q : P.powE f (xI q)=P.mulF f (P.mulF (P.powE f q) (P.powE f q)).
Proof. unfold P.powE,lin3w08_pow.mulF. cbn [fst snd]. rewrite lin3w08_pow.pow_xI. f_equal. lia. Qed.
Lemma powE_1 f : P.powE f xH=f. Proof. unfold P.powE. rewrite Z.pow_1_r,Z.mul_1_r. destruct f;reflexivity. Qed.
Lemma powU_id f p : exists M,forall w,M<=w -> lin3w48_pow.powUW w f p=P.powE f p.
Proof.
 induction p as [q (M & IH)|q (M & IH)|].
 - set (h:=P.powE f q) in *. exists (Z.max M (Z.max (Z.log2 (fst (P.mulF h h))+1) (Z.log2 (fst (P.mulF f (P.mulF h h)))+1))). intros w U.
   cbn [lin3w48_pow.powUW]. cbv zeta. rewrite IH,powE_I by lia. fold h. unfold lin3w48_pow.mulUW. rewrite (upW_id w (P.mulF h h)) by lia. apply upW_id. lia.
 - set (h:=P.powE f q) in *. exists (Z.max M (Z.log2 (fst (P.mulF h h))+1)). intros w U.
   cbn [lin3w48_pow.powUW]. cbv zeta. rewrite IH,powE_O by lia. fold h. apply upW_id. lia.
 - exists 0. intros w _. symmetry. exact (powE_1 f).
Qed.
Lemma powD_id f p : exists M,forall w,M<=w -> lin3w48_pow.powDW w f p=P.powE f p.
Proof.
 induction p as [q (M & IH)|q (M & IH)|].
 - set (h:=P.powE f q) in *. exists (Z.max M (Z.max (Z.log2 (fst (P.mulF h h))+1) (Z.log2 (fst (P.mulF f (P.mulF h h)))+1))). intros w U.
   cbn [lin3w48_pow.powDW]. cbv zeta. rewrite IH,powE_I by lia. fold h. unfold lin3w48_pow.mulDW. rewrite (dnW_id w (P.mulF h h)) by lia. apply dnW_id. lia.
 - set (h:=P.powE f q) in *. exists (Z.max M (Z.log2 (fst (P.mulF h h))+1)). intros w U.
   cbn [lin3w48_pow.powDW]. cbv zeta. rewrite IH,powE_O by lia. fold h. apply dnW_id. lia.
 - exists 0. intros w _. symmetry. exact (powE_1 f).
Qed.
Lemma upN_ev a : Ev a -> Ev (fun w=>@P.upN w (a w)).
Proof. apply (ev_app (fun w x=>@P.upN w x)). intro x. exists (Z.log2 (fst x)+1). intros W U. exact (upW_id W x U). Qed.
Lemma dnN_ev a : Ev a -> Ev (fun w=>@P.dnN w (a w)).
Proof. apply (ev_app (fun w x=>@P.dnN w x)). intro x. exists (Z.log2 (fst x)+1). intros W U. exact (dnW_id W x U). Qed.
Lemma mulU_ev a b : Ev a -> Ev b -> Ev (fun w=>@P.mulU w (a w) (b w)).
Proof.
 intros A B. apply (ev_app (fun w x=>@P.mulU w (a w) x));[intro y|exact B]. apply (ev_app (fun w x=>@P.mulU w x y));[intro x|exact A].
 exists (Z.log2 (fst (P.mulF x y))+1). intros W U. exact (upW_id W (P.mulF x y) U).
Qed.
Lemma mulD_ev a b : Ev a -> Ev b -> Ev (fun w=>@P.mulD w (a w) (b w)).
Proof.
 intros A B. apply (ev_app (fun w x=>@P.mulD w (a w) x));[intro y|exact B]. apply (ev_app (fun w x=>@P.mulD w x y));[intro x|exact A].
 exists (Z.log2 (fst (P.mulF x y))+1). intros W U. exact (dnW_id W (P.mulF x y) U).
Qed.
Lemma powU_ev a p : Ev a -> Ev (fun w=>@P.powU w (a w) p).
Proof.
 apply (ev_app (fun w x=>@P.powU w x p)). intro x. destruct (powU_id x p) as (M & H). exists (896+Z.max M (Z.log2 (fst x)+1)). intros W U.
 cbv beta. unfold P.powU. cbn [P.wB wd ex]. cbv zeta. unfold P.expB. rewrite upW_id by lia. apply H. lia.
Qed.
Lemma powD_ev a p : Ev a -> Ev (fun w=>@P.powD w (a w) p).
Proof.
 apply (ev_app (fun w x=>@P.powD w x p)). intro x. destruct (powD_id x p) as (M & H). exists (896+Z.max M (Z.log2 (fst x)+1)). intros W U.
 cbv beta. unfold P.powD. cbn [P.wB wd ex]. cbv zeta. unfold P.expB. rewrite dnW_id by lia. apply H. lia.
Qed.
Lemma capS_ev a : Ev a -> Ev (fun w=>@P.capS w (a w)).
Proof. apply (ev_app (fun w x=>@P.capS w x)). intro x. exists x. intros W U. unfold P.capS. cbn [P.wB wd ex]. lia. Qed.
Lemma capB_ev a : Ev a -> Ev (fun w=>@P.capB w (a w)).
Proof. apply (ev_app (fun w x=>@P.capB w x)). intro x. exists x. intros W U. unfold P.capB. cbn [P.wB wd ex]. apply Z.leb_le. lia. Qed.
Lemma wS_ev : Ev (fun w=>@P.wS w). Proof. exists 0. reflexivity. Qed.
Local Opaque lin3ex7_pow.mulU lin3ex7_pow.mulD lin3ex7_pow.upN lin3ex7_pow.dnN lin3ex7_pow.powU lin3ex7_pow.powD lin3ex7_pow.capS lin3ex7_pow.capB lin3ex7_pow.wS Z.pow Z.mul Z.add Z.sub Z.leb Z.eqb Z.max.
Ltac ev0 := first [assumption|simple apply ev_c|simple apply mulU_ev|simple apply mulD_ev|simple apply upN_ev|simple apply dnN_ev|simple apply powU_ev|simple apply powD_ev|simple apply capS_ev|simple apply capB_ev|simple apply wS_ev].
Ltac gen := first [simple apply ev_if|simple apply ev_2|simple apply ev_1].
Lemma mxU_ev a : Ev a -> Ev (fun w=>T.mxU (a w)). Proof. apply ev_1. Qed.
Lemma lxU_ev i : Ev (fun w=>@T.lxU w i).
Proof. induction i as [|i IH];cbn [T.lxU];cbv zeta;repeat first [ev0|simple apply mxU_ev]. Qed.
Lemma lamD_ev i : Ev (fun w=>@P.lamD w i).
Proof. induction i as [|i IH];cbn [P.lamD];unfold P.nextD;cbv zeta;repeat first [ev0|simple apply (ev_1 P.muD)]. Qed.
Lemma zpU_ev a e : Ev a -> Ev (fun w=>@T.zpU w (a w) e). Proof. intro A. destruct e;cbn [T.zpU];ev0. exact A. Qed.
Lemma zpD_ev a e : Ev a -> Ev (fun w=>@T.zpD w (a w) e). Proof. intro A. destruct e;cbn [T.zpD];ev0. exact A. Qed.
Lemma kU_ev k j : Ev (fun w=>@T.kU w k j). Proof. induction j as [|j IH];cbn [T.kU];repeat first [ev0|simple apply lxU_ev]. Qed.
Lemma kL_ev k j : Ev (fun w=>@T.kL w k j). Proof. induction j as [|j IH];cbn [T.kL];repeat first [ev0|simple apply lamD_ev]. Qed.
Lemma leZ_ev a b : Ev a -> Ev b -> Ev (fun w=>@F.leZ w (a w) (b w)).
Proof. intros A B. unfold F.leZ. repeat first [ev0|gen]. Qed.
Local Opaque lin3ex7_c_w48_fast.leZ lin3ex7_c_w11_tests.zpU lin3ex7_c_w11_tests.zpD lin3ex7_c_w11_tests.lxU lin3ex7_c_w11_tests.kU lin3ex7_c_w11_tests.kL lin3ex7_pow.lamD.
Ltac ev1 := first [ev0|simple apply leZ_ev|simple apply zpU_ev|simple apply zpD_ev|simple apply lxU_ev|simple apply lamD_ev|simple apply kU_ev|simple apply kL_ev].
Lemma ent_ev a b c d e f g h : Ev a -> Ev b -> Ev c -> Ev d -> Ev e -> Ev f -> Ev g -> Ev h ->
 Ev (fun w=>lin3w48_fast.Build_ent (a w) (b w) (c w) (d w) (e w) (f w) (g w) (h w)).
Proof.
 intros (M1 & X1) (M2 & X2) (M3 & X3) (M4 & X4) (M5 & X5) (M6 & X6) (M7 & X7) (M8 & X8).
 exists (Z.max M1 (Z.max M2 (Z.max M3 (Z.max M4 (Z.max M5 (Z.max M6 (Z.max M7 M8))))))). intros W U. rewrite X1,X2,X3,X4,X5,X6,X7,X8 by lia. reflexivity.
Qed.
Lemma entOf_ev j X a b c d : Ev a -> Ev b -> Ev c -> Ev d -> Ev (fun w=>@F.entOf w j X (a w) (b w) (c w) (d w)).
Proof. intros. unfold F.entOf. apply ent_ev;repeat first [ev1|simple apply mxU_ev|simple apply (ev_1 P.muD)|simple apply (ev_1 T.decD)]. Qed.
Lemma direct_ev k X j : Ev (fun w=>@F.direct w k X j). Proof. unfold F.direct. apply entOf_ev;ev1. Qed.
Lemma stepU_ev a : Ev a -> Ev (fun w=>@F.stepU w (a w)). Proof. intro. unfold F.stepU. cbv zeta. repeat first [ev1|simple apply mxU_ev]. Qed.
Lemma nextD_ev a : Ev a -> Ev (fun w=>@P.nextD w (a w)). Proof. intro. unfold P.nextD. cbv zeta. repeat first [ev1|simple apply (ev_1 P.muD)]. Qed.
Lemma tabs_ev X n : forall j a b c d,Ev a -> Ev b -> Ev c -> Ev d -> Ev (fun w=>@F.tabs w X n j (a w) (b w) (c w) (d w)).
Proof.
 induction n as [|n IH];intros j a b c d A B C D;cbn [F.tabs];cbv zeta;[apply ev_c|]. apply (ev_2 (@cons _));[apply entOf_ev;assumption|].
 apply (IH (S j) (fun w=>@F.stepU w (a w)) (fun w=>@P.nextD w (b w)) (fun w=>@P.mulU w (@P.mulU w (1,34) (@P.powU w (a w) 15)) (c w)) (fun w=>@P.mulD w (@P.mulD w (1022,24) (@P.powD w (b w) 15)) (d w)));
 repeat first [ev1|simple apply stepU_ev|simple apply nextD_ev].
Qed.
Lemma table_ev0 k X n : Ev (fun w=>@F.table w k X n). Proof. unfold F.table. apply tabs_ev;ev1. Qed.
Lemma getE_ev k X tb j : Ev tb -> Ev (fun w=>@F.getE w k X (tb w) j).
Proof. apply (ev_app (fun w x=>@F.getE w k X x j)). intro x. unfold F.getE. destruct (nth_error x j);[apply ev_c|apply direct_ev]. Qed.
Local Opaque lin3ex7_c_w48_fast.getE lin3ex7_c_w48_fast.table lin3ex7_c_w48_fast.direct.
Ltac tst := intros;unfold F.safeE,F.zeroE,F.highE,F.overE,F.underE,F.over3E,F.tollE,F.gUe,F.gDe;repeat first [ev1|simple apply (ev_1 lin3w48_fast.eMU)|simple apply (ev_1 lin3w48_fast.eLU)
 |simple apply (ev_1 lin3w48_fast.eMD)|simple apply (ev_1 lin3w48_fast.eLD)|simple apply (ev_1 lin3w48_fast.eKU)|simple apply (ev_1 lin3w48_fast.eKL)|simple apply (ev_1 lin3w48_fast.eTD)|simple apply (ev_1 lin3w48_fast.eTU)|simple apply ev_if].
Lemma safeE_ev e U X : Ev e -> Ev (fun w=>@F.safeE w (e w) U X). Proof. tst. Qed.
Lemma zeroE_ev e U X : Ev e -> Ev (fun w=>@F.zeroE w (e w) U X). Proof. tst. Qed.
Lemma highE_ev e U I X : Ev e -> Ev (fun w=>@F.highE w (e w) U I X). Proof. tst. Qed.
Lemma overE_ev e U I X : Ev e -> Ev (fun w=>@F.overE w (e w) U I X). Proof. tst. Qed.
Lemma underE_ev e U I X : Ev e -> Ev (fun w=>@F.underE w (e w) U I X). Proof. tst. Qed.
Lemma over3E_ev e U I X : Ev e -> Ev (fun w=>@F.over3E w (e w) U I X). Proof. tst. Qed.
Lemma tollE_ev e U I X : Ev e -> Ev (fun w=>@F.tollE w (e w) U I X). Proof. tst. Qed.
Local Opaque lin3ex7_c_w48_fast.safeE lin3ex7_c_w48_fast.zeroE lin3ex7_c_w48_fast.highE lin3ex7_c_w48_fast.overE lin3ex7_c_w48_fast.underE lin3ex7_c_w48_fast.over3E lin3ex7_c_w48_fast.tollE.
Ltac ev2 := first [assumption|simple apply ev_c|simple apply wS_ev|simple apply safeE_ev|simple apply zeroE_ev|simple apply highE_ev|simple apply overE_ev|simple apply underE_ev|simple apply over3E_ev|simple apply tollE_ev|simple apply getE_ev|simple apply table_ev0|simple apply direct_ev|simple apply ev_if].
Lemma cutE_ev e U M X : Ev e -> Ev (fun w=>@F.cutE w (e w) U M X). Proof. intro. unfold F.cutE. repeat ev2. Qed.
Local Opaque lin3ex7_c_w48_fast.cutE.
Lemma allE_ev (f:P.Width->nat->bool) l : (forall i,Ev (fun w=>f w i)) -> Ev (fun w=>F.allE (f w) l).
Proof. intro H. induction l as [|i l IH];cbn [F.allE];[apply ev_c|]. apply ev_if;[apply H|exact IH|apply ev_c]. Qed.
Lemma upF_ev k X tb z U4 us : Ev tb -> Ev (fun w=>@F.upF w k X (tb w) z U4 us).
Proof.
 intro A. unfold F.upF. apply ev_if;[apply (ev_1 (Z.leb (Z.of_nat k)));apply wS_ev| |apply ev_c]. apply (allE_ev (fun w=>@F.aboveE w k X (tb w) U4 us)). intro i.
 unfold F.aboveE. cbv zeta. repeat first [simple apply cutE_ev|ev2].
Qed.
Ltac ev3 := first [simple apply cutE_ev|simple apply upF_ev|ev2].
Lemma levelF_ev k z X FF U2 U3 U4 us : Ev (fun w=>@F.levelF w k z X FF U2 U3 U4 us). Proof. unfold F.levelF. cbv zeta. repeat ev3. Qed.
Lemma restF_ev k z X U2 U3 U4 us : Ev (fun w=>@F.restF w k z X U2 U3 U4 us). Proof. unfold F.restF. cbv zeta. repeat ev3. Qed.
Lemma restUF_ev k z X U2 U3 U4 us : Ev (fun w=>@F.restUF w k z X U2 U3 U4 us). Proof. unfold F.restUF,F.oddRowE. cbv zeta. repeat ev3. Qed.
Lemma levelEF_ev k z X FF U2 U3 U4 us : Ev (fun w=>@E.levelEF w k z X FF U2 U3 U4 us). Proof. unfold E.levelEF,E.evenRowE. cbv zeta. repeat ev3. Qed.
Local Opaque lin3ex7_c_w48_fast.levelF lin3ex7_c_w48_fast.restF lin3ex7_c_w48_fast.restUF lin3ex7_c_w54_wfast.levelEF.
Ltac num := unfold N.ltT,N.gtT,N.leT,N.geT,N.underP,N.aboveP,N.limitP,N.pairU,N.pairD,N.powU2,N.powD2;repeat first [ev1|simple apply ev_if].
Lemma leT_ev k Q c a : Ev (fun w=>@N.leT w k Q c a). Proof. num. Qed.
Lemma geT_ev k Q c a : Ev (fun w=>@N.geT w k Q c a). Proof. num. Qed.
Lemma gtT_ev k Q c a : Ev (fun w=>@N.gtT w k Q c a). Proof. num. Qed.
Lemma stopT_ev k s Q : Ev (fun w=>@N.stopT w k s Q). Proof. unfold N.stopT. destruct s;num. Qed.
Lemma rootT_ev k r C : Ev (fun w=>@N.rootT w k r C). Proof. unfold N.rootT. destruct r;cbn [N.classT];num. Qed.
Lemma gapT_ev k C : Ev (fun w=>@G.gapT w k C). Proof. unfold G.gapT. num. Qed.
Lemma ogapT_ev k C : Ev (fun w=>@G.ogapT w k C). Proof. unfold G.ogapT. num. Qed.
Lemma liftT_ev k Q : Ev (fun w=>@G.liftT w k Q). Proof. unfold G.liftT. num. Qed.
Local Opaque lin3ex7_c_y03_num.stopT lin3ex7_c_y03_num.rootT lin3ex7_c_y03_gap.gapT lin3ex7_c_y03_gap.ogapT lin3ex7_c_y03_gap.liftT lin3ex7_c_y03_num.leT lin3ex7_c_y03_num.gtT.
Lemma sizeT_ev k z r : Ev (fun w=>@L.sizeT w k z r).
Proof. unfold L.sizeT. repeat first [simple apply ev_c|simple apply ev_if|simple apply (ev_1 (Z.leb (Z.of_nat z+16)));apply wS_ev]. Qed.
Lemma paidF_ev k X FF U2 : Ev (fun w=>@L.paidF w k X FF U2). Proof. unfold L.paidF. cbv zeta. repeat ev3. Qed.
Lemma oddF_ev k X FF U2 : Ev (fun w=>@L.oddF w k X FF U2). Proof. unfold L.oddF. cbv zeta. repeat ev3. Qed.
Lemma lowF_ev k X FF U2 : Ev (fun w=>@L.lowF w k X FF U2). Proof. unfold L.lowF. cbv zeta. repeat ev3. Qed.
Local Opaque lin3ex7_c_y03_level.sizeT lin3ex7_c_y03_level.paidF lin3ex7_c_y03_level.oddF lin3ex7_c_y03_level.lowF.
Lemma rowsT_ev k z r : Ev (fun w=>@L.rowsT w k z r).
Proof.
 unfold L.rowsT. cbv zeta. destruct (L0.gW r);repeat first [simple apply levelF_ev|simple apply restF_ev|simple apply restUF_ev|simple apply levelEF_ev|simple apply paidF_ev|simple apply oddF_ev|simple apply lowF_ev|ev3].
Qed.
Local Opaque lin3ex7_c_y03_level.rowsT.
Lemma common_ev n0 z r : Ev (fun w=>@L.commonT w n0 z r).
Proof. unfold L.commonT. cbv zeta. repeat first [simple apply sizeT_ev|simple apply stopT_ev|simple apply rootT_ev|simple apply rowsT_ev|simple apply ev_if|simple apply ev_c]. Qed.
Local Opaque lin3ex7_c_y03_level.commonT.
Lemma extra_ev k r : Ev (fun w=>@L.extraT w k r). Proof. unfold L.extraT. repeat ev3. Qed.
Local Opaque lin3ex7_c_y03_level.extraT.
Lemma route_ev k r : Ev (fun w=>L.routeT (@L.extraT w k) k r).
Proof.
 unfold L.routeT,L.pinchT,L.foldT. destruct (L0.gS r),(L0.gR r),(L0.gW r);repeat first [simple apply extra_ev|simple apply ev_c|simple apply ev_if].
Qed.
Ltac ev4 := first [simple apply common_ev|simple apply route_ev|simple apply ev_c|simple apply cutE_ev|simple apply direct_ev|simple apply gapT_ev|simple apply ogapT_ev|simple apply liftT_ev|simple apply ev_if].
Lemma reg_ev n0 z r : Ev (fun w=>@L.regT w n0 z r). Proof. unfold L.regT. cbv zeta. repeat ev4. Qed.
Lemma regAny_ev n0 z r : Ev (fun w=>@lin3ex7_levels.regAnyW w n0 z r).
Proof.
 unfold lin3ex7_levels.regAnyW,lin3ex7_levels.foldThreeW,lin3ex7_c_x54_level.regT1,lin3ex7_c_x59_level.regT2,lin3ex7_c_ex1_branch.fullT. repeat first [simple apply reg_ev|ev4].
Qed.
Lemma needT_ev k r d : Ev (fun w=>@K.needT w k r d). Proof. destruct d;cbn [K.needT];repeat ev4. Qed.
Local Opaque lin3ex7_c_y03_kid.needT.
Lemma kid_ev n0 z c r : Ev (fun w=>@K.kidT w n0 z c r).
Proof. unfold K.kidT. cbv zeta. destruct (K.needOf c r);repeat first [simple apply needT_ev|ev4]. Qed.
Lemma switch_ev n0 z r : Ev (fun w=>@lin3ex7_c_ex1_branch.switchT w n0 z r).
Proof.
 unfold lin3ex7_c_ex1_branch.switchT. cbv zeta. repeat first [simple apply sizeT_ev|simple apply leT_ev|simple apply gtT_ev|simple apply rootT_ev|simple apply paidF_ev|simple apply restF_ev|simple apply ev_if|simple apply ev_c].
Qed.
Lemma kidAny_ev n0 z r : Ev (fun w=>@lin3ex7_levels.kidAnyW w n0 z r).
Proof.
 unfold lin3ex7_levels.kidAnyW,lin3ex7_c_x52_kid.voidT,lin3ex7_c_x56_kid.threeT,lin3ex7_c_x61_kid.twoT. cbv zeta. repeat first [simple apply kid_ev|simple apply switch_ev|ev4].
Qed.
Theorem table_ev k t : exists M,forall W,M<=W -> lin3ex7_levels.tableW (wdt:=wd W) k t=lin3ex7_levels.tableW (wdt:=ex) k t.
Proof.
 change (Ev (fun w=>@lin3ex7_levels.tableW w k t)). unfold lin3ex7_levels.tableW. destruct (k mod 4)%nat as [|[|[|[|m]]]];destruct t;
 repeat first [simple apply ev_c|simple apply regAny_ev|simple apply kidAny_ev|simple apply ev_if].
Qed.
Theorem exact_enough k t : lin3ex7_levels.tableW (wdt:=ex) k t=true -> exists M,forall W,M<=W -> lin3ex7_levels.tableW (wdt:=wd W) k t=true.
Proof. intro H. destruct (table_ev k t) as (M & E1). exists M. intros W U. rewrite (E1 W U). exact H. Qed.
End Exact.
