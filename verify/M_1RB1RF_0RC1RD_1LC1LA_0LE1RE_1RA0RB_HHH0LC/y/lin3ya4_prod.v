(* lin3ya4_prod, by hand (stage lin3ya4): THE CHILD PRODUCT CHECKER, stated once over the base lin3ya0, the stop test an argument (the child's twin of lin3ya3_prod.prodG and lin3ya3_line.lineG).
   kidG st n0 z t = route and sizes &&& st (stop) &&& rootT, rootK (root) &&& twoK (row two) &&& tailK (rows from three up).  Every test reads its own part of the table.
   kidStopSound st : what a stop test has to give: the last turn is Q, and lin3ya4_prop.StopK (lin3xu1's StopM, its First part asked only of a First root).  The flag tells it whether the First part is asked for.
   A new stop = one test + one lemma (orK keeps soundness; kid_keep: nothing accepted is lost).  One pair is refused: an occupied root at date 3 mod 4 with a row two that is not paid.
   The seed gap at a First root is an alternative, not a premise (coupling K4), no pairing of row two with roots (coupling K2).  No level cap; the number width is the base's class argument.  No level, no step bound. *)
From BusyCoq Require BB62 TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3e699_guard lin3y03_num lin3ya0_z_y03_num lin3y03_gap lin3ya0_z_y03_gap lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3xe2_num.
From L3 Require lin3f18_sweep lin3xv2_kid lin3x04_dec lin3ya0_z_w48_c_w17_step lin3xs4_reg lin3xs4_over lin3xh0_reg lin3ya0_width lin3xv1_margin lin3x05_shape lin3x05_case lin3x05_cross lin3x05_guard lin3x05_child lin3xo5_root lin3xh1_root lin3xh1_contact lin3xj5_kid lin3w43_face lin3w23_marker lin3e671_law lin3e668_law lin3e695_law lin3e223_place lin3e653_start lin3e437_six lin3e554_source lin3e659_bound lin3e729_caller lin3e786_switch lin3e786_test lin3e83_law lin3f27_link lin3f27_fold lin3w07_pair lin3w24_tight lin3w48_c_w12_level lin3v18_second lin3xs9_kid lin3xs4_kid lin3v23_rows lin3v23_head lin3ex4_kid lin3xt3_two
 lin3ya0_z_w48_c_w37_level lin3ya0_z_w48_c_w24_two lin3ya0_z_ex4_kid lin3ya3_z_xt3_floorodd lin3ya8_z_xt3_kid lin3ya8_z_xt3_two lin3ya8_z_xs4_kid lin3ya8_z_xu1_kid lin3ya8_z_xs9_kid lin3ya4_two3 lin3ya4_prop lin3ya4_rows.
From L3 Require Import lin3xs4_reg.
From L3 Require Import lin3ya0_free.
Local Open Scope nat_scope.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation vK k := (lin3e729_caller.returnFields (lin3e437_six.secondD k) (lin3e554_source.initialUpper k) (horizonX k)).
Local Notation MG n := (21+lin3f27_link.botMg (vK (level n)))%Z.
Local Notation FR n := (lin3f27_link.botFront lin3f27_link.FE (vK (level n))).
Local Notation capped k := (lin3x05_guard.contact k<=lin3e9_unit.AP (lin3e41_tow.dP (lin3e257_measured.lowD k 3)))%Z.
Local Notation contact4 k := (lin3x05_guard.contact k<=4*4^Z.of_nat (lin3e223_place.upperP k))%Z.
Local Notation isFirst := lin3ex4_kid.isFirst.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Notation TwoKid := lin3ya4_prop.TwoKid.
Local Notation RootKid := lin3ya4_prop.RootKid.
Local Notation KidRows := lin3ya8_z_xs4_kid.KidRows.
Local Notation lineStep := lin3ya8_z_xs4_kid.lineStep.
Local Notation none := lin3ya4_prop.none.
(* ROW TWO: one test for each kind *)
Definition twoK (k:nat) (X F U:Z) (kd:secKind) : bool := match kd with
 | SPaid => (U+4<=?F)%Z &&& bigT k U &&& cutE (direct k X 0) U (F+1)%Z X
 | STight => paidF k X F U
 | SOdd => (U+4<=?F)%Z &&& lin3ya3_z_xt3_floorodd.odd20F k X F U
 | SEven => if lowF k X F U then true else lin3ya8_z_xt3_kid.low3F k X F U
 | SZero => false end.
Theorem two_kid n z F U kd : let k:=level n in k=z+7 -> Z.of_nat (finalK k)=F -> twoK k (scaleT k) F U kd=true ->
 Z.of_nat (horizonX k)=U /\ lin3e786_test.secondOK k=true /\ (exists mg fr3,(22<=mg<=23)%Z /\ TwoKid n mg fr3) /\
 (kd=SPaid -> lin3e786_switch.secondToll k=true /\ lin3w07_pair.secondEnds0 n /\ bigT k U=true /\ lin3ya0_z_w48_c_w12_level.cutT k 0 U (F+1)%Z (scaleT k)=true).
Proof.
 intros k Kz EF T. assert (K:7<=k) by (clear -Kz;lia). pose proof (scale_ok k) as EX.
 assert (Rg:forall v,(22<=21+lin3f27_link.botMg v<=23)%Z) by (intro v;pose proof (lin3f27_fold.botMg_bound v);lia).
 destruct kd;cbn [twoK] in T;[| | | |discriminate T].
 - apply both in T. destruct T as (T & Cu). apply both in T. destruct T as (Dn & Bg). apply Z.leb_le in Dn. rewrite cut_e in Cu.
   destruct (lin3ya0_z_w48_c_w37_level.second_only n (scaleT k) F U K EX EF Cu Dn) as (E2 & St & S2 & SE).
   split;[exact E2|]. split;[exact S2|]. split;[|intros _;exact (conj St (conj SE (conj Bg Cu)))]. do 2 eexists. split;[|exact (lin3ya4_prop.two_second n z Kz St (proj1 (lin3ya0_z_ex4_kid.cut_second n (scaleT k) F U K EX EF Cu)) (or_introl SE))]. exact (Rg _).
 - apply both in T. destruct T as (Dn & T). apply Z.leb_le in Dn. rewrite lin3ya3_z_xt3_floorodd.odd20_eq in T.
   destruct (lin3ya3_z_xt3_floorodd.odd20_facts k (scaleT k) F U K EX EF T) as (E2 & Tl & S2 & Od & Ok & J & Big & Pd & Ma & Mb).
   split;[exact E2|]. split;[exact S2|]. split;[|discriminate].
   assert (O:lin3xt3_two.oddTwo k).
   { split;[exact Tl|]. split;[exact Od|]. split;[exact Ok|]. split;[clear -E2 EF Dn;lia|]. split;[exact Big|]. split;[exact Pd|]. split;[exact Ma|exact Mb]. }
   do 2 eexists. split;[|intro fr;exact (lin3ya8_z_xt3_two.two_odd n z Kz O fr)]. exact (Rg _).
 - assert (Lw:Z.of_nat (horizonX k)=U /\ lin3e786_test.secondOK k=true /\ lin3x04_dec.lowDec k).
   { destruct (lowF k (scaleT k) F U) eqn:L.
     - rewrite low_eq in L. destruct (lin3ya0_z_w48_c_w17_step.low_facts k (scaleT k) F U K EX EF L) as (E2 & _ & S2 & Ld). exact (conj E2 (conj S2 Ld)).
     - rewrite lin3ya8_z_xt3_kid.low3_eq in T. destruct (lin3ya8_z_xt3_kid.low3_facts k (scaleT k) F U K EX EF T) as (E2 & _ & S2 & Ld). exact (conj E2 (conj S2 Ld)). }
   destruct Lw as (E2 & S2 & Ld).
   split;[exact E2|]. split;[exact S2|]. split;[|discriminate]. do 2 eexists. split;[|intro fr;exact (lin3ya8_z_xt3_two.two_low n z fr Kz Ld)]. exact (Rg _).
 - rewrite paid_eq in T. destruct (lin3ya0_z_w48_c_w24_two.paid_facts k (scaleT k) F U K EX EF T) as (E2 & St & S2 & SP).
   split;[exact E2|]. split;[exact S2|]. split;[|discriminate]. do 2 eexists. split;[|exact (lin3ya4_prop.two_second n z Kz St (lin3xs9_kid.tight_mark n K SP) (or_intror SP))]. exact (Rg _).
Qed.
(* ROOT: the kind and the date mod 4; the gap of an occupied root is a theorem (lin3xv2_kid.occ_gap_always), not a test *)
Definition isPaid (kd:secKind) : bool := match kd with SPaid => true | _ => false end.
Definition rootK (k:nat) (r:rootKind) (C:Z) (kd:secKind) : bool := let c:=(C mod 4)%Z in match r with
 | First | FirstOdd => true
 | Extra => if (c=?1)%Z then true else (c=?3)%Z
 | Void => if (c=?0)%Z then true else (c=?2)%Z
 | Low | High => if (c=?1)%Z then true else (c=?3)%Z &&& isPaid kd
 | Mid => (c=?3)%Z &&& isPaid kd end.
Lemma date4 k C a : Z.of_nat (rootDate k)=C -> (C mod 4=?Z.of_nat a)%Z=true -> rootDate k mod 4=a.
Proof. exact (mod_nat k C a). Qed.
Lemma odd_of a b : a mod 4=b -> b=1 \/ b=3 -> a mod 2=1.
Proof. intros M B. pose proof (Nat.div_mod a 4 ltac:(clear;lia)) as D. symmetry. destruct B as [->| ->];[apply (Nat.mod_unique _ 2 (2*(a/4)))|apply (Nat.mod_unique _ 2 (2*(a/4)+1))];clear - D M;lia. Qed.
Lemma occ_one_facts n r : let k:=level n in 7<=k -> rootDate k mod 4=1 -> (r=Low \/ r=High) -> rootP k r -> capped k /\ contact4 k /\ lin3w43_face.enterOcc n.
Proof.
 intros k K M [-> | ->] RP;unfold rootP in RP;cbv zeta in RP.
 - destruct (lin3x05_case.case_one k K M RP) as (OC & Cc). split;[exact (lin3x05_guard.case_cap k K OC)|]. split;[exact Cc|exact (lin3xs4_kid.enter_case n K OC)].
 - assert (Bw:lin3xh1_contact.highW k).
   { destruct RP as [Lo Hi]. split;[exact Lo|]. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (lin3e41_tow.dP (lin3e257_measured.lowD k 3))) ltac:(clear;lia) ltac:(clear;lia)) as Pw. cbv zeta. clear - Hi Pw. lia. }
   destruct (lin3xh1_root.facts_w k K M Bw) as (Pr & XA & _). split;[exact XA|]. split;[exact (lin3xj5_kid.high_four k RP)|exact (lin3w43_face.enter_high n K M Pr)].
Qed.
Lemma occ_three_facts n z r : let k:=level n in k=z+7 -> (64<=lin3e83_law.pK k)%Z -> rootDate k mod 4=3 -> (r=Low \/ r=Mid \/ r=High) -> rootP k r -> lin3e786_switch.secondToll k=true -> capped k /\ contact4 k /\ lin3w43_face.enterOcc n.
Proof.
 intros k Kz Pk M R RP St. assert (K:7<=k) by (clear -Kz;lia). pose proof (lin3w23_marker.last_marker k K Pk) as Mq.
 assert (OR:lin3x05_cross.occRoot k).
 { unfold rootP in RP. cbv zeta in RP. destruct R as [-> |[-> | ->]].
   - exact (lin3x05_shape.occ_root_low n z Kz M RP St Mq). - exact (lin3x05_shape.occ_root_middle n z Kz M RP St Mq). - exact (lin3xo5_root.occ_root_high n z Kz M RP St Mq). }
 destruct OR as (OC & X4 & _). split;[exact (lin3x05_guard.case_cap k K OC)|]. split;[exact X4|exact (lin3xs4_kid.enter_case n K OC)].
Qed.
Lemma sizes_k n z : level n=z+7 -> 12<=rootDate (level n) /\ 20<=rootDate (level n) /\ rootDate (level n)+4<=lastTurn (level n) /\ 2*(8*level n+64)<=rootDate (level n).
Proof. intro Kz. pose proof (lin3x05_shape.root_big n z Kz) as B. pose proof (lin3xv1_margin.root_margin4 (level n) ltac:(lia)) as M. cbv zeta in B. lia. Qed.
(* root and row two together *)
Theorem head_kid n z fi r C F U kd : let k:=level n in k=z+7 -> fi=isFirst r \/ lin3f18_sweep.seedGap k -> rootT k r C=true -> Z.of_nat (finalK k)=F -> rootK k r C kd=true -> twoK k (scaleT k) F U kd=true ->
 Z.of_nat (horizonX k)=U /\ lin3e786_test.secondOK k=true /\ exists la lb mg fr,(22<=mg<=23)%Z /\ lin3ya4_prop.HeadK n fi la lb mg fr.
Proof.
 intros k Kz Hf Ro EF Rk Tw. assert (K:7<=k) by (clear -Kz;lia). destruct (sizes_k n z Kz) as (C12 & C20 & Cq & Big). fold k in C12,C20,Cq,Big.
 destruct (root_ok k r C K Ro) as (V & Pk & RP). destruct (two_kid n z F U kd Kz EF Tw) as (E2 & S2 & (mg & f3 & Mg & Two) & Pd).
 split;[exact E2|]. split;[exact S2|].
 assert (Sp:(exists fr,RootKid n fi fr) -> exists la lb mg0 fr0,(22<=mg0<=23)%Z /\ lin3ya4_prop.HeadK n fi la lb mg0 fr0).
 { intros (fr & R). exists none,none,mg,f3. split;[exact Mg|exact (lin3ya4_prop.head_split n z fi fr mg f3 Kz R (Two fr))]. }
 assert (Oc:(r=Low \/ r=Mid \/ r=High) -> (r=Low \/ r=High) /\ (C mod 4=?1)%Z=true \/ (C mod 4=?3)%Z=true /\ isPaid kd=true -> exists la lb mg0 fr0,(22<=mg0<=23)%Z /\ lin3ya4_prop.HeadK n fi la lb mg0 fr0).
 { intros R3 Cs. assert (Gp:rootDate k mod 2=1 -> lin3x05_child.occGap k) by (intro Od;exact (lin3xv2_kid.occ_gap_always k K Pk Od)). destruct Cs as [(R1 & M)|(M & P)].
   - apply Sp. pose proof (date4 k C 1 V M) as M1. destruct (occ_one_facts n r K M1 R1 RP) as (Ca & Cc & En). exists lin3f27_link.F1. exact (lin3ya4_prop.root_occ n _ K C12 Cq M1 Ca Cc En (Gp (odd_of _ _ M1 (or_introl eq_refl)))).
   - pose proof (date4 k C 3 V M) as M3. destruct kd;try discriminate P. destruct (Pd eq_refl) as (St & SE & Bg & Cu). destruct (occ_three_facts n z r Kz Pk M3 R3 RP St) as (Ca & Cc & En).
     do 4 eexists. split;[|exact (lin3ya4_prop.head_occ_three n z _ Kz C12 Cq M3 Ca Cc En (Gp (odd_of _ _ M3 (or_intror eq_refl))) St (lin3ya4_two3.child_second_free n z (scaleT k) F U Kz M3 C20 (scale_ok k) EF Bg Cu E2 Cc SE))].
     pose proof (lin3f27_fold.botMg_bound (vK k)) as B. subst k. clear -B. lia. }
 unfold rootK in Rk. cbv zeta in Rk. unfold rootP in RP. cbv zeta in RP. destruct r.
 - apply Sp. destruct Hf as [->|Sg];[exact (lin3ya4_prop.root_first n K C12 Cq RP)|exact (lin3ya4_prop.root_first_gap n _ K C12 Cq RP Sg)].
 - apply Sp. destruct Hf as [->|Sg];[exact (lin3ya4_prop.root_first n K C12 Cq RP)|exact (lin3ya4_prop.root_first_gap n _ K C12 Cq RP Sg)].
 - apply Sp. destruct RP as (NF & Fu). refine (lin3ya4_prop.root_extra n _ K C12 Cq NF Fu _). destruct (C mod 4=?1)%Z eqn:M;[left;exact (date4 k C 1 V M)|right;exact (date4 k C 3 V Rk)].
 - apply Sp. refine (lin3ya4_prop.root_void n _ K C12 Cq RP _). destruct (C mod 4=?0)%Z eqn:M;[left;exact (date4 k C 0 V M)|right;exact (date4 k C 2 V Rk)].
 - rename Rk into A. apply Oc;[tauto|]. destruct (C mod 4=?1)%Z;[left;split;[tauto|reflexivity]|right;exact (both _ _ A)].
 - rename Rk into A. apply Oc;[tauto|]. right. exact (both _ _ A).
 - rename Rk into A. apply Oc;[tauto|]. destruct (C mod 4=?1)%Z;[left;split;[tauto|reflexivity]|right;exact (both _ _ A)].
Qed.
(* THE STOP TEST *)
(* the flag: the stop is asked for its First part too *)
Definition kidStop : Type := nat->bool->stopKind->Z->bool.
Definition kidStopSound (st:kidStop) : Prop := forall n0 z fi,let k:=level (S n0) in k=z+7 -> k mod 4=0 -> 1<=z -> (64<=lin3e83_law.pK k)%Z -> rootDate k+4<=lastTurn k -> 2*(8*k+64)<=rootDate k ->
 forall s Q,st n0 fi s Q=true -> exists hh cb,lin3ya4_prop.StopK (S n0) fi hh cb.
(* a First root: the First part, or the ordinary part when the seed gap holds *)
Definition stopR (st:kidStop) (n0:nat) (r:rootKind) (s:stopKind) (C Q:Z) : bool := if st n0 (isFirst r) s Q then true else isFirst r &&& gapT (level (S n0)) C &&& st n0 false s Q.
Definition orK (new old:kidStop) : kidStop := fun n0 fi s Q => if new n0 fi s Q then true else old n0 fi s Q.
Theorem orK_sound a b : kidStopSound a -> kidStopSound b -> kidStopSound (orK a b).
Proof. intros A B n0 z fi k Kz K4 Z1 Pk Cq Big s Q H. unfold orK in H. destruct (a n0 fi s Q) eqn:E;[exact (A n0 z fi Kz K4 Z1 Pk Cq Big s Q E)|exact (B n0 z fi Kz K4 Z1 Pk Cq Big s Q H)]. Qed.
Lemma orK_new a b n0 r s Q : a n0 r s Q=true -> orK a b n0 r s Q=true. Proof. intro H. unfold orK. rewrite H. reflexivity. Qed.
Lemma orK_old a b n0 r s Q : b n0 r s Q=true -> orK a b n0 r s Q=true. Proof. intro H. unfold orK. destruct (a n0 r s Q);[reflexivity|exact H]. Qed.
(* THE PRODUCT *)
Definition partsK (n0 z:nat) (t:ProdLevel) : bool := let k:=level (S n0) in let X:=scaleT k in let F:=((pC t-12)/4)%Z in
 rootT k (pR t) (pC t) &&& rootK k (pR t) (pC t) (snd (pTwo t)) &&& twoK k X F (fst (pTwo t)) (snd (pTwo t)) &&& lin3ya4_rows.tailK k z X (fst (pTwo t)) (pRows t).
Definition kidG (st:kidStop) (n0 z:nat) (t:ProdLevel) : bool := let k:=level (S n0) in
 Nat.eqb k (z+7) &&& Nat.leb 1 z &&& Nat.eqb (k mod 4) 0 &&& stopR st n0 (pR t) (pS t) (pC t) (pQ t) &&& partsK n0 z t.
Theorem kid_step st : kidStopSound st -> forall n0 z t (src:Q*tape),c0 -[tm]->+ src -> entryF n0 z src -> kidG st n0 z t=true -> lineStep (S n0) z src.
Proof.
 intros Ss n0 z t src Start Nx H. unfold kidG,partsK in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply both in H. destruct H as (H & P). apply both in H. destruct H as (H & St). apply both in H. destruct H as (H & K4). apply both in H. destruct H as (Kz & Z1).
 apply Nat.eqb_eq in Kz,K4. apply Nat.leb_le in Z1. do 3 (apply both in P;let A:=fresh "A" in destruct P as (P & A)).
 assert (K:7<=k) by (clear -Kz;lia). destruct (sizes_k (S n0) z Kz) as (C12 & _ & Cq & Big). destruct (root_ok k _ _ K P) as (V & Pk & RP).
 pose proof (final_ok k (pC t) ltac:(clear -V C12;fold k in C12;lia) V) as EF.
 assert (Fl:exists fi,st n0 fi (pS t) (pQ t)=true /\ (fi=isFirst (pR t) \/ lin3f18_sweep.seedGap k)).
 { unfold stopR in St. destruct (st n0 (isFirst (pR t)) (pS t) (pQ t)) eqn:E;[exists (isFirst (pR t));exact (conj E (or_introl eq_refl))|]. apply both in St. destruct St as (St & E0). apply both in St. destruct St as (_ & G).
   exists false. exact (conj E0 (or_intror (gap_ok k (pC t) K Pk V G))). }
 destruct Fl as (fi & St' & Hf). destruct (head_kid (S n0) z fi _ _ _ _ _ Kz Hf P EF A1 A0) as (E2 & S2 & la & lb & mg & fr & Mg & Hd).
 destruct (Ss n0 z fi Kz K4 Z1 Pk Cq Big _ _ St') as (hh & cb & SM).
 exact (lin3ya4_prop.child_level n0 z _ hh cb la lb mg fr src Kz K4 Z1 SM Hd (lin3ya4_rows.rows_kid (S n0) z _ _ Kz E2 S2 A mg fr la lb Mg) Start Nx).
Qed.
Lemma stopR_keep st st' n0 r s C Q : (forall fi s Q,st n0 fi s Q=true -> st' n0 fi s Q=true) -> stopR st n0 r s C Q=true -> stopR st' n0 r s C Q=true.
Proof. intros A H. unfold stopR in *. destruct (st n0 (isFirst r) s Q) eqn:E;[rewrite (A _ _ _ E);reflexivity|]. destruct (st' n0 (isFirst r) s Q);[reflexivity|]. apply both in H. destruct H as (H & B). rewrite H,(A _ _ _ B). reflexivity. Qed.
Theorem kid_keep st st' n0 z t : (forall fi s Q,st n0 fi s Q=true -> st' n0 fi s Q=true) -> kidG st n0 z t=true -> kidG st' n0 z t=true.
Proof. intros A H. unfold kidG in *. cbv zeta in *. apply both in H. destruct H as (H & P). apply both in H. destruct H as (H & S). rewrite H,(stopR_keep st st' n0 _ _ _ _ A S). exact P. Qed.
(* on stored tables, as a branch for lin3ya0_free.orR *)
Definition kidAny (st:kidStop) (n0 z:nat) (t:lin3xh0_reg.anyLevel) : bool :=
 match t with lin3xh0_reg.Reg r => kidG st n0 z (lin3xs4_over.prodOf r) | lin3xh0_reg.Uni r => kidG st n0 z (lin3xs4_over.prodOfU r) | _ => false end.
Theorem kidAny_kid st : kidStopSound st -> kidSoundF (kidAny st).
Proof.
 intro Ss. apply kid_seam. intros n0 z t src St En T _. destruct t as [r|r|r];cbn [kidAny] in T;[|discriminate T|];exact (kid_step st Ss n0 z _ src St En T).
Qed.
Lemma kid_route st n0 z t : kidG st n0 z t=true -> level (S n0) mod 4=0.
Proof. intro H. unfold kidG in H. cbv zeta in H. do 2 (apply both in H;destruct H as (H & _)). apply both in H. exact (proj1 (Nat.eqb_eq _ _) (proj2 H)). Qed.
Theorem kidAny_reg st : regSoundF (kidAny st).
Proof. intros n0 z t src St En T M. exfalso. destruct t as [r|r|r];cbn [kidAny] in T;[|discriminate T|];exact (M (kid_route st n0 z _ T)). Qed.
Theorem kidAny_keep st st' n0 z t : (forall fi s Q,st n0 fi s Q=true -> st' n0 fi s Q=true) -> kidAny st n0 z t=true -> kidAny st' n0 z t=true.
Proof. intros A H. destruct t as [r|r|r];cbn [kidAny] in *;[|discriminate H|];exact (kid_keep st st' n0 z _ A H). Qed.
End WidthS.
