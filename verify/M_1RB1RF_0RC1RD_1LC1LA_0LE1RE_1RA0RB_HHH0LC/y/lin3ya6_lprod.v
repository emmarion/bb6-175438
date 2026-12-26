(* lin3ya6_lprod (stage lin3ya6): THE CHECKER prodL = prodB (lin3ya6_prod) WITH LEANING ROWS: one more row state in the row test, nothing else.
     class_stepL : the statement level: any stop, a root of either class, rows of that class as a map of runs;
     classL      : classB, or directT with lin3ya6_lrows.stateL false, or againT with stateL true;   prodL one two : numbers &&& stop lists &&& classL;
     prodL_step, bothL_reg, bothL_kid : sound for every width and level, any stop lists;   prodL_keep, bothL_keep : prodB is contained, for all tables and widths.
   No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require lin3xs4_over lin3xh0_reg lin3xv1_margin lin3e83_law lin3e671_law lin3e668_law lin3e699_guard lin3e223_place lin3ya6_parts lin3xt2_prod lin3ya6_lean lin3ya6_lrows.
From L3 Require Import lin3r_rules lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level.
From L3 Require Import lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3ya3_z_xe2_num lin3xs4_reg lin3ya3_z_xs4_reg lin3xu1_four lin3ya3_z_xu1_four lin3ya0_free lin3ya1_cond lin3ya1_parts lin3ya1_tests lin3ya3_prod lin3ya1_wide lin3ya6_proot lin3ya6_prows lin3ya6_prod.
From L3 Require lin3ya0_width lin3ya1_all.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation upperP := lin3e223_place.upperP.
Local Notation rowsDirectL := lin3ya6_lrows.rowsDirectL.
Local Notation rowsAgainL := lin3ya6_lrows.rowsAgainL.
Local Notation stateL := lin3ya6_lrows.stateL.
Local Open Scope nat_scope.
Theorem class_stepL n0 z : level (S n0)=z+7 -> stopC n0 z -> (rootDirect n0 z /\ rowsDirectL n0 z) \/ (rootAgain n0 z /\ rowsAgainL n0 z) -> regStep n0 z.
Proof.
 intros Kz (mm & St) [(Ro & (B & En & Rw))|(Ro & (B & B1 & En & Rw))].
 - destruct (Ro mm St) as (R & Wk & La). exact (lin3ya6_lean.product_BL n0 z mm R B Kz St Wk La En (Rw _)).
 - destruct (Ro mm St) as (R & Ef & Wk & La). rewrite <-Ef in Rw. exact (lin3ya6_lean.product_againL n0 z mm R B B1 Kz St Wk La En Rw).
Qed.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition classL (k z:nat) (t:ProdLevel) : bool := if classB k z t then true else let F:=((pC t-12)/4)%Z in
 if directT k (pC t) then stateL false k z F t else againT k (pC t) &&& stateL true k z F t.
Definition prodL (one two:stopTest) (n0 z:nat) (t:ProdLevel) : bool := let k:=level (S n0) in
 numC k z t &&& (if one n0 (pS t) (pQ t) then true else two n0 (pS t) (pQ t)) &&& classL k z t.
Definition rowsOf (n0 z:nat) : Prop := (rootDirect n0 z /\ rowsDirect n0 z) \/ (rootAgain n0 z /\ rowsAgain n0 z) \/ (rootDirect n0 z /\ rowsDirectL n0 z) \/ (rootAgain n0 z /\ rowsAgainL n0 z).
Theorem of_step n0 z : level (S n0)=z+7 -> stopC n0 z -> rowsOf n0 z -> regStep n0 z.
Proof. intros Kz St [H|[H|[H|H]]];[apply (class_step n0 z Kz St);left|apply (class_step n0 z Kz St);right|apply (class_stepL n0 z Kz St);left|apply (class_stepL n0 z Kz St);right];exact H. Qed.
Theorem classL_sound n0 z t : numC (level (S n0)) z t=true -> classL (level (S n0)) z t=true ->
 Z.of_nat (rootDate (level (S n0)))=pC t /\ (64<=lin3e83_law.pK (level (S n0)))%Z /\ rowsOf n0 z.
Proof.
 intros N H. unfold classL in H. destruct (classB (level (S n0)) z t) eqn:Cb.
 { destruct (class_sound n0 z t N Cb) as (V & P & G). split;[exact V|]. split;[exact P|]. unfold rowsOf. tauto. }
 clear Cb. destruct (num_facts _ _ _ N) as (Kz & Z1 & A0). cbv zeta in H. destruct (directT (level (S n0)) (pC t)) eqn:D.
 - destruct (direct_sound n0 z _ Kz D) as (V & P & Ro). split;[exact V|]. split;[exact P|]. do 2 right. left. split;[exact Ro|].
   exact (lin3ya6_lrows.stateL_sound n0 z Kz _ t (final_ok _ (pC t) ltac:(clear - A0;lia) V) H).
 - apply both in H. destruct H as (G & H). destruct (again_sound n0 z _ Kz G) as (V & P & M & X11 & Ro). split;[exact V|]. split;[exact P|]. do 3 right. split;[exact Ro|].
   refine (lin3ya6_lrows.stateLA_sound n0 z Kz _ t (final_ok _ (pC t) ltac:(clear - A0;lia) V) M _ H). pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP (level (S n0)))) ltac:(lia)) as X0. clear - X11 X0. lia.
Qed.
Theorem prodL_step one two n0 z t : oneSound one -> twoSound two -> prodL one two n0 z t=true -> regStep n0 z.
Proof.
 intros Os Ts H. unfold prodL in H. cbv zeta in H. apply both in H. destruct H as (H & Cl). apply both in H. destruct H as (N & St).
 destruct (num_facts _ _ _ N) as (Kz & Z1 & A0). destruct (classL_sound n0 z t N Cl) as (V & P64 & G). assert (K:7<=level (S n0)) by (clear - Kz;lia).
 pose proof (lin3xv1_margin.root_margin4 _ K) as Mg. assert (Cq:rootDate (level (S n0))<lastTurn (level (S n0))) by (clear - Mg;lia).
 assert (Big:2*(8*level (S n0)+64)<=rootDate (level (S n0))) by (clear - V A0;lia).
 refine (of_step n0 z Kz _ G). destruct (one n0 (pS t) (pQ t)) eqn:O.
 - destruct (proj2 Os n0 z Kz Z1 P64 _ _ O) as (_ & Sk). eexists. exact (Sk Cq Big).
 - destruct (proj2 Ts n0 z Kz Z1 P64 _ _ St) as (_ & Sk). eexists. exact (proj1 (Sk Cq)).
Qed.
(* any stop theorem in place of the stop test *)
Theorem classL_free n0 z t : numC (level (S n0)) z t=true -> classL (level (S n0)) z t=true -> stopC n0 z -> regStep n0 z.
Proof. intros N Cl St. exact (of_step n0 z (proj1 (num_facts _ _ _ N)) St (proj2 (proj2 (classL_sound n0 z t N Cl)))). Qed.
Lemma prodL_route one two n0 z t : oneSound one -> twoSound two -> prodL one two n0 z t=true -> level (S n0) mod 4<>0.
Proof.
 intros (A & _) (B & _) H. unfold prodL in H. cbv zeta in H. apply both in H. destruct H as (H & _). apply both in H. destruct H as (_ & H).
 destruct (one n0 (pS t) (pQ t)) eqn:O;[exact (A _ _ _ O)|exact (B _ _ _ H)].
Qed.
Theorem prodL_keep one two n0 z t : prodB one two n0 z t=true -> prodL one two n0 z t=true.
Proof. intro H. unfold prodB in H. unfold prodL. cbv zeta in *. apply both in H. destruct H as (H & C). rewrite H. unfold classL. rewrite C. reflexivity. Qed.
Theorem prodL_more one two one' two' n0 z t : (forall s Q,one n0 s Q=true -> one' n0 s Q=true) -> (forall s Q,two n0 s Q=true -> two' n0 s Q=true) -> prodL one two n0 z t=true -> prodL one' two' n0 z t=true.
Proof.
 intros A B H. unfold prodL in *. cbv zeta in *. apply both in H. destruct H as (H & C). apply both in H. destruct H as (N & S). rewrite N,C.
 destruct (one n0 (pS t) (pQ t)) eqn:O;[rewrite (A _ _ O);reflexivity|]. rewrite (B _ _ S). destruct (one' n0 (pS t) (pQ t));reflexivity.
Qed.
(* ON STORED TABLES *)
Definition bothL (one two:stopTest) (n0 z:nat) (t:lin3xh0_reg.anyLevel) : bool :=
 match t with lin3xh0_reg.Reg r => prodL one two n0 z (lin3xs4_over.prodOf r) | lin3xh0_reg.Uni r => prodL one two n0 z (lin3xs4_over.prodOfU r) | _ => false end.
Theorem bothL_reg one two : oneSound one -> twoSound two -> regSoundF (bothL one two).
Proof. intros A B n0 z t src St En T _. destruct t as [r|r|r];cbn [bothL] in T;[|discriminate T|];exact (prodL_step one two n0 z _ A B T src St En). Qed.
Theorem bothL_kid one two : oneSound one -> twoSound two -> kidSoundF (bothL one two).
Proof. intros A B n0 z t src St En T M. exfalso. destruct t as [r|r|r];cbn [bothL] in T;[|discriminate T|];exact (prodL_route one two n0 z _ A B T M). Qed.
Theorem bothL_keep one two n0 z t : bothB one two n0 z t=true -> bothL one two n0 z t=true.
Proof. intro H. destruct t as [r|r|r];cbn [bothB bothL] in *;[|discriminate H|];exact (prodL_keep one two n0 z _ H). Qed.
Definition prodTL : nat->nat->lin3xh0_reg.anyLevel->bool := bothL oneW twoAll.
Theorem prodTL_reg : regSoundF prodTL. Proof. exact (bothL_reg _ _ oneW_sound twoAll_sound). Qed.
Theorem prodTL_kid : kidSoundF prodTL. Proof. exact (bothL_kid _ _ oneW_sound twoAll_sound). Qed.
Theorem prodTL_keep n0 z t : prodTB n0 z t=true -> prodTL n0 z t=true. Proof. exact (bothL_keep oneW twoAll n0 z t). Qed.
End WidthS.
Theorem soundL : soundR (@prodTL).
Proof. intro w. exact (conj (@prodTL_reg w) (@prodTL_kid w)). Qed.
