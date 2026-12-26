(* lin3ya6_prod (stage lin3ya6): THE CHECKER prodB, pinch and fold: one stop list, one root test, one row test.
     prodB one two = numbers &&& (one-visit stop or two-visit stop) &&& ((directT &&& rowsT) or (againT &&& rowsA)).
   The stop tests are ARGUMENTS (lin3ya3_prod.stopTest with oneSound / twoSound): a new stop is one orS and nothing here changes.  Root and rows meet in the root class alone: ordinary, or walked once more through row two.
   prodB_step, bothB_reg, bothB_kid : sound for every width and level.   prodB_keep : prodW one two (lin3ya1_wide) is contained, for all tables and widths; so prodTW is contained in prodTB (prodTB_keep), nothing left over.
   No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require lin3xs4_over lin3xh0_reg lin3xv1_margin lin3ya8_z_xt7_root lin3e83_law lin3e671_law lin3e668_law lin3e699_guard lin3e223_place lin3x05_guard lin3ya6_parts lin3xt2_prod lin3ya2_wfast lin3ya2_wstate lin3xu0_kind.
From L3 Require Import lin3r_rules lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level.
From L3 Require Import lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3ya3_z_xe2_num lin3xs4_reg lin3ya3_z_xs4_reg lin3xu1_four lin3ya3_z_xu1_four lin3ya0_free lin3ya1_cond lin3ya1_parts lin3ya1_tests lin3ya3_prod lin3ya1_wide lin3ya6_proot lin3ya6_prows.
From L3 Require lin3ya0_width lin3ya1_all.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation upperP := lin3e223_place.upperP.
Local Open Scope nat_scope.
(* the statement level: any stop, any root of either class with rows of that class *)
Theorem class_step n0 z : level (S n0)=z+7 -> stopC n0 z -> (rootDirect n0 z /\ rowsDirect n0 z) \/ (rootAgain n0 z /\ rowsAgain n0 z) -> regStep n0 z.
Proof.
 intros Kz (mm & St) [(Ro & (ws & En & Rw))|(Ro & (ws & ws1 & En & Rw))] src Start Nx.
 - destruct (Ro mm St) as (R & Wk & La). exact (lin3ya6_parts.product_B n0 z mm R ws Kz St Wk La En (Rw _) src Start Nx).
 - destruct (Ro mm St) as (R & Ef & Wk & La). rewrite <-Ef in Rw. exact (lin3ya6_parts.product_again n0 z mm R ws ws1 Kz St Wk La En Rw src Start Nx).
Qed.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition classB (k z:nat) (t:ProdLevel) : bool := let F:=((pC t-12)/4)%Z in
 if directT k (pC t) then rowsT k z F t else againT k (pC t) &&& rowsA k z F t.
Definition prodB (one two:stopTest) (n0 z:nat) (t:ProdLevel) : bool := let k:=level (S n0) in
 numC k z t &&& (if one n0 (pS t) (pQ t) then true else two n0 (pS t) (pQ t)) &&& classB k z t.
Theorem class_sound n0 z t : numC (level (S n0)) z t=true -> classB (level (S n0)) z t=true ->
 Z.of_nat (rootDate (level (S n0)))=pC t /\ (64<=lin3e83_law.pK (level (S n0)))%Z /\ ((rootDirect n0 z /\ rowsDirect n0 z) \/ (rootAgain n0 z /\ rowsAgain n0 z)).
Proof.
 intros N H. destruct (num_facts _ _ _ N) as (Kz & Z1 & A0). unfold classB in H. cbv zeta in H. destruct (directT (level (S n0)) (pC t)) eqn:D.
 - destruct (direct_sound n0 z _ Kz D) as (V & P & Ro). split;[exact V|]. split;[exact P|]. left. split;[exact Ro|].
   exact (rowsT_sound n0 z Kz _ t Z1 (final_ok _ (pC t) ltac:(clear - A0;lia) V) H).
 - apply both in H. destruct H as (G & H). destruct (again_sound n0 z _ Kz G) as (V & P & M & X11 & Ro). split;[exact V|]. split;[exact P|]. right. split;[exact Ro|].
   refine (rowsA_sound n0 z Kz _ t Z1 (final_ok _ (pC t) ltac:(clear - A0;lia) V) M _ H). pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP (level (S n0)))) ltac:(lia)) as X0. clear - X11 X0. lia.
Qed.
Theorem prodB_step one two n0 z t : oneSound one -> twoSound two -> prodB one two n0 z t=true -> regStep n0 z.
Proof.
 intros Os Ts H. unfold prodB in H. cbv zeta in H. apply both in H. destruct H as (H & Cl). apply both in H. destruct H as (N & St).
 destruct (num_facts _ _ _ N) as (Kz & Z1 & A0). destruct (class_sound n0 z t N Cl) as (V & P64 & G). assert (K:7<=level (S n0)) by (clear - Kz;lia).
 pose proof (lin3xv1_margin.root_margin4 _ K) as Mg. assert (Cq:rootDate (level (S n0))<lastTurn (level (S n0))) by (clear - Mg;lia).
 assert (Big:2*(8*level (S n0)+64)<=rootDate (level (S n0))) by (clear - V A0;lia).
 refine (class_step n0 z Kz _ G). destruct (one n0 (pS t) (pQ t)) eqn:O.
 - destruct (proj2 Os n0 z Kz Z1 P64 _ _ O) as (_ & Sk). eexists. exact (Sk Cq Big).
 - destruct (proj2 Ts n0 z Kz Z1 P64 _ _ St) as (_ & Sk). eexists. exact (proj1 (Sk Cq)).
Qed.
(* ANY STOP THEOREM in place of the stop test *)
Theorem class_free n0 z t : numC (level (S n0)) z t=true -> classB (level (S n0)) z t=true -> stopC n0 z -> regStep n0 z.
Proof. intros N Cl St. exact (class_step n0 z (proj1 (num_facts _ _ _ N)) St (proj2 (proj2 (class_sound n0 z t N Cl)))). Qed.
Lemma prodB_route one two n0 z t : oneSound one -> twoSound two -> prodB one two n0 z t=true -> level (S n0) mod 4<>0.
Proof.
 intros (A & _) (B & _) H. unfold prodB in H. cbv zeta in H. apply both in H. destruct H as (H & _). apply both in H. destruct H as (_ & H).
 destruct (one n0 (pS t) (pQ t)) eqn:O;[exact (A _ _ _ O)|exact (B _ _ _ H)].
Qed.
(* INCLUSION of the older product, any stop lists *)
Lemma mod13 C : (C mod 4=?1)%Z=true -> (C mod 4=?3)%Z=false.
Proof. intro H. apply Z.eqb_eq in H. rewrite H. reflexivity. Qed.
Lemma direct_rows k z t : directT k (pC t)=true -> oldT k z ((pC t-12)/4)%Z t=true -> classB k z t=true.
Proof. intros D O. unfold classB. cbv zeta. rewrite D. unfold rowsT. rewrite O. reflexivity. Qed.
Lemma old_paid k z F t : oldA k z F t=true -> oldT k z F t=true.
Proof. unfold oldA,oldT. destruct (snd (pTwo t));try discriminate. exact (fun H=>H). Qed.
Lemma again_rows k z t : againT k (pC t)=true -> oldA k z ((pC t-12)/4)%Z t=true -> classB k z t=true.
Proof. intros G O. unfold classB. cbv zeta. destruct (directT k (pC t));[unfold rowsT;rewrite (old_paid _ _ _ _ O);reflexivity|]. rewrite G. unfold rowsA. rewrite O. reflexivity. Qed.
Lemma plain_dir k r C : plainR r=true -> rootT k r C=true -> directT k C=true.
Proof. intros P H. apply (direct_plain k r C);[|exact H]. destruct r;try discriminate P;tauto. Qed.
Theorem parts_in n0 z o t : partsM n0 z o t=true -> classB (level (S n0)) z t=true.
Proof.
 intro Pt. unfold partsM,zeroPartM,headM in Pt. cbv zeta in Pt. set (k:=level (S n0)) in *.
 destruct (snd (pTwo t)) eqn:Kd.
 5:{ apply both in Pt. destruct Pt as (Pt & Rw). apply both in Pt. destruct Pt as (Pl & Ro). apply (direct_rows k z t (plain_dir k _ _ Pl Ro)). unfold oldT. rewrite Kd. exact Rw. }
 all:apply both in Pt;destruct Pt as (Pt & Tl);destruct (plainR (pR t)) eqn:Pl;
  [apply both in Pt;destruct Pt as (Ro & Se);apply (direct_rows k z t (plain_dir k _ _ Pl Ro));unfold oldT;rewrite Kd,Se;exact Tl|].
 all:unfold occM,occOne,occThreeM in Pt;destruct (pC t mod 4=?1)%Z eqn:M1;
  [apply both in Pt;destruct Pt as (Se & Ro);apply direct_rows;[|unfold oldT;rewrite Kd,Se;exact Tl];
   destruct (rootT k (pR t) (pC t)) eqn:Rt;
   [apply (direct_one k (pR t) _ M1);[destruct (pR t);try discriminate Ro;tauto|exact Rt]
   |apply both in Ro;destruct Ro as (_ & Rw);exact (direct_wide k _ M1 Rw)]|].
 all:do 4 (apply both in Pt;let A:=fresh "B" in destruct Pt as (Pt & A));try discriminate B2.
 apply again_rows;[apply (again_parts k (pR t) _ Pt);[destruct (pR t);try discriminate B1;tauto|exact B0]|]. unfold oldA. rewrite Kd,B. exact Tl.
Qed.
Lemma rowsW_old k z F t : rowsW k z F t=oldT k z F t. Proof. unfold rowsW,oldT. destruct (snd (pTwo t));reflexivity. Qed.
Theorem wide_in n0 z t : wideP n0 z t=true -> classB (level (S n0)) z t=true.
Proof.
 intro H. unfold wideP in H. cbv zeta in H. rewrite rowsW_old in H. destruct (lin3ya8_z_xt7_root.rootFullT (level (S n0)) (pC t)) eqn:Rf;[exact (direct_rows _ z t (direct_full _ _ Rf) H)|].
 do 3 (apply both in H;let A:=fresh "R" in destruct H as (H & A)). apply (again_rows _ z t (again_occ _ _ H R0)). unfold oldA. unfold oldT in R. destruct (snd (pTwo t));try discriminate R1. exact R.
Qed.
Theorem prodB_keep one two n0 z t : prodW one two n0 z t=true -> prodB one two n0 z t=true.
Proof.
 intro H. unfold prodW in H. unfold prodB. cbv zeta in H|-*. apply both in H. destruct H as (N & H). apply both in H. destruct H as (S & P). rewrite N,S.
 destruct (partsM n0 z (one n0 (pS t) (pQ t)) t) eqn:Q;[exact (parts_in n0 z _ t Q)|exact (wide_in n0 z t P)].
Qed.
(* a longer stop list accepts more *)
Theorem prodB_more one two one' two' n0 z t : (forall s Q,one n0 s Q=true -> one' n0 s Q=true) -> (forall s Q,two n0 s Q=true -> two' n0 s Q=true) -> prodB one two n0 z t=true -> prodB one' two' n0 z t=true.
Proof.
 intros A B H. unfold prodB in *. cbv zeta in *. apply both in H. destruct H as (H & C). apply both in H. destruct H as (N & S). rewrite N,C.
 destruct (one n0 (pS t) (pQ t)) eqn:O;[rewrite (A _ _ O);reflexivity|]. rewrite (B _ _ S). destruct (one' n0 (pS t) (pQ t));reflexivity.
Qed.
(* ON STORED TABLES *)
Definition bothB (one two:stopTest) (n0 z:nat) (t:lin3xh0_reg.anyLevel) : bool :=
 match t with lin3xh0_reg.Reg r => prodB one two n0 z (lin3xs4_over.prodOf r) | lin3xh0_reg.Uni r => prodB one two n0 z (lin3xs4_over.prodOfU r) | _ => false end.
Theorem bothB_reg one two : oneSound one -> twoSound two -> regSoundF (bothB one two).
Proof. intros A B n0 z t src St En T _. destruct t as [r|r|r];cbn [bothB] in T;[|discriminate T|];exact (prodB_step one two n0 z _ A B T src St En). Qed.
Theorem bothB_kid one two : oneSound one -> twoSound two -> kidSoundF (bothB one two).
Proof. intros A B n0 z t src St En T M. exfalso. destruct t as [r|r|r];cbn [bothB] in T;[|discriminate T|];exact (prodB_route one two n0 z _ A B T M). Qed.
Theorem bothB_keep one two n0 z t : prodAnyW one two n0 z t=true -> bothB one two n0 z t=true.
Proof. intro H. destruct t as [r|r|r];cbn [prodAnyW bothB] in *;[|discriminate H|];exact (prodB_keep one two n0 z _ H). Qed.
Definition prodTB : nat->nat->lin3xh0_reg.anyLevel->bool := bothB oneW twoAll.
Theorem prodTB_reg : regSoundF prodTB. Proof. exact (bothB_reg _ _ oneW_sound twoAll_sound). Qed.
Theorem prodTB_kid : kidSoundF prodTB. Proof. exact (bothB_kid _ _ oneW_sound twoAll_sound). Qed.
Theorem prodTB_keep n0 z t : prodTW n0 z t=true -> prodTB n0 z t=true. Proof. exact (bothB_keep oneW twoAll n0 z t). Qed.
End WidthS.
Theorem soundB : soundR (@prodTB).
Proof. intro w. exact (conj (@prodTB_reg w) (@prodTB_kid w)). Qed.
