(* lin3ya3_prod, by hand (stage lin3ya3): THE REGULAR PRODUCT STATED ONCE, over the base lin3ya0, the stop tests as arguments.
   prodG one two = numbers &&& (one-visit stop test OR two-visit stop test) &&& row parts of lin3xu1_four (partsM).  oneSound / twoSound: what a stop test has to satisfy.
   A later stop costs one test and one soundness lemma: `orS new one` is sound when both are, and accepts whatever `one` accepted (prod_keep).
   Same shape as lin3xs4_reg.prodLevelT, lin3xu1_four.prodLevelM, lin3xs8_prod.prodFullT, lin3xu4_wreg.wordRegT: they differ in the stop test only.  No level, no step bound. *)
From BusyCoq Require BB62 TM.
From L3 Require lin3xs4_reg lin3ya3_z_xs4_four lin3ya3_z_exv_num lin3xs4_product lin3ya3_z_xs4_product lin3e20_zone lin3e223_place lin3e257_measured lin3e504_hist lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e786_test lin3e83_law lin3ex4_pass lin3f27_link lin3w48_c_w12_level lin3ya0_z_xf5_kid lin3ya0_z_xh1_reg lin3ya3_z_xs4_more lin3ya3_z_xs4_parts lin3xs4_product lin3ya3_z_xs4_product lin3xs4_roots lin3xs4_rows lin3ya3_z_xs4_stop lin3ya3_z_xs4_tails lin3ya0_z_y03_gap.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3ya3_z_xe2_num.
From L3 Require Import lin3xs4_reg lin3ya3_z_xs4_reg.
From L3 Require lin3ya0_width lin3xs4_over lin3xh0_reg lin3ya3_z_xs4_more lin3xt4_reg lin3ya3_z_xt4_reg lin3ya3_oddpass lin3ya3_z_xs8_stop lin3ya3_z_xs8_test.
From L3 Require Import lin3xu1_four lin3ya3_z_xu1_four.
From L3 Require Import lin3ya0_free.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation bigT := lin3w48_c_w12_level.bigT.
Local Notation F1 := lin3f27_link.F1.
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation upperP := lin3e223_place.upperP.
Local Notation Pnx := lin3e20_zone.Pnx.
Local Notation RootLaw := lin3ya3_z_xs4_parts.RootLaw.
Local Notation RootLawB := lin3xs4_roots.RootLawB.
Local Notation RootOK := lin3ya3_z_xs4_product.RootOK.
Local Notation SecondLaw := lin3ya3_z_xs4_parts.SecondLaw.
Local Notation SecondOK := lin3ya3_z_xs4_parts.SecondOK.
Local Notation TailLaw := lin3ya3_z_xs4_parts.TailLaw.
Local Notation RestOK := lin3ya3_z_xs4_parts.RestOK.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation mark k := (lin3e659_bound.wideMarker (lin3e257_measured.lowD k 3) (lin3e504_hist.due k 0) (S (lastTurn k))).
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition stopTest : Type := nat->stopKind->Z->bool.
Definition oneSound (one:stopTest) : Prop := (forall n0 s Q,one n0 s Q=true -> level (S n0) mod 4<>0) /\
 forall n0 z,level (S n0)=z+7 -> 1<=z -> (64<=lin3e83_law.pK (level (S n0)))%Z -> forall s Q,one n0 s Q=true ->
  Z.of_nat (lastTurn (level (S n0)))=Q /\ (rootDate (level (S n0))<lastTurn (level (S n0)) -> 2*(8*level (S n0)+64)<=rootDate (level (S n0)) -> StopOK (S n0) z (S (lastTurn (level (S n0))))).
Definition twoSound (two:stopTest) : Prop := (forall n0 s Q,two n0 s Q=true -> level (S n0) mod 4<>0) /\
 forall n0 z,level (S n0)=z+7 -> 1<=z -> (64<=lin3e83_law.pK (level (S n0)))%Z -> forall s Q,two n0 s Q=true ->
  Z.of_nat (lastTurn (level (S n0)))=Q /\ (rootDate (level (S n0))<lastTurn (level (S n0)) -> StopOK (S n0) z (S (S (lastTurn (level (S n0))))) /\ 0<mark (level (S n0))).
Definition orS (new old:stopTest) : stopTest := fun n0 s Q => if new n0 s Q then true else old n0 s Q.
Theorem orS_one a b : oneSound a -> oneSound b -> oneSound (orS a b).
Proof. intros (A0 & A) (B0 & B). split;[intros n0 s Q H|intros n0 z Kz Z1 P s Q H];unfold orS in H;destruct (a n0 s Q) eqn:E;[exact (A0 _ _ _ E)|exact (B0 _ _ _ H)|exact (A n0 z Kz Z1 P s Q E)|exact (B n0 z Kz Z1 P s Q H)]. Qed.
Theorem orS_two a b : twoSound a -> twoSound b -> twoSound (orS a b).
Proof. intros (A0 & A) (B0 & B). split;[intros n0 s Q H|intros n0 z Kz Z1 P s Q H];unfold orS in H;destruct (a n0 s Q) eqn:E;[exact (A0 _ _ _ E)|exact (B0 _ _ _ H)|exact (A n0 z Kz Z1 P s Q E)|exact (B n0 z Kz Z1 P s Q H)]. Qed.
Lemma orS_keep a b n0 s Q : b n0 s Q=true -> orS a b n0 s Q=true. Proof. intro H. unfold orS. destruct (a n0 s Q);[reflexivity|exact H]. Qed.
Lemma orS_new a b n0 s Q : a n0 s Q=true -> orS a b n0 s Q=true. Proof. intro H. unfold orS. rewrite H. reflexivity. Qed.
(* THE PRODUCT *)
Definition numF (k z:nat) (t:ProdLevel) : bool := Nat.eqb k (z+7) &&& Nat.leb 1 z &&& (2*(8*Z.of_nat k+64)<=?pC t)%Z &&& (pC t+3<=?pQ t)%Z.
Definition prodG (one two:stopTest) (n0 z:nat) (t:ProdLevel) : bool := numF (level (S n0)) z t &&&
 let o:=one n0 (pS t) (pQ t) in (if o then true else two n0 (pS t) (pQ t)) &&& partsM n0 z o t.
Lemma prod_route one two n0 z t : oneSound one -> twoSound two -> prodG one two n0 z t=true -> level (S n0) mod 4<>0.
Proof.
 intros (A & _) (B & _) H. unfold prodG in H. cbv zeta in H. apply both in H. destruct H as (_ & H). apply both in H. destruct H as (H & _).
 destruct (one n0 (pS t) (pQ t)) eqn:O;[exact (A _ _ _ O)|exact (B _ _ _ H)].
Qed.
Theorem prod_step one two : oneSound one -> twoSound two -> forall n0 z t (src:Q*tape),c0 -[tm]->+ src -> entryF n0 z src -> prodG one two n0 z t=true ->
 exists dst,src -[tm]->+ dst /\ entryF (S n0) (S z) dst.
Proof.
 intros Os Ts n0 z t src. intros Start Nx H. unfold prodG,numF,partsM,zeroPartM,headM in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply both in H. destruct H as (H & Pt). apply both in Pt. destruct Pt as (St & Pt). do 3 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 apply Nat.eqb_eq in H. rename H into Kz. apply Nat.leb_le in A1. apply Z.leb_le in A,A0. rename A1 into Z1.
 assert (K:7<=k) by (clear - Kz;lia).
 assert (Dt:exists r,rootT k r (pC t)=true \/ lin3ya0_z_xh1_reg.rootW k (pC t)=true).
 { destruct (snd (pTwo t)) eqn:Kd;
   try (apply both in Pt;destruct Pt as (Pt & _);destruct (plainR (pR t));[apply both in Pt;destruct Pt as (Pt & _);exists (pR t);left;exact Pt|];
     unfold occM,occOne,occThreeM in Pt;destruct (pC t mod 4=?1)%Z;[apply both in Pt;destruct Pt as (_ & Pt);destruct (rootT k (pR t) (pC t)) eqn:Rt;[exists (pR t);left;exact Rt|apply both in Pt;destruct Pt as (_ & Pt);exists High;right;exact Pt]
      |apply both in Pt;destruct Pt as (Pt & _);apply both in Pt;destruct Pt as (_ & Pt);exists (pR t);left;exact Pt]).
   apply both in Pt. destruct Pt as (Pt & _). apply both in Pt. destruct Pt as (_ & Pt). exists (pR t). left. exact Pt. }
 assert (VP:Z.of_nat (rootDate k)=pC t /\ (64<=lin3e83_law.pK k)%Z).
 { destruct Dt as (r & [D|D]);[destruct (root_ok k r _ K D) as (V & P & _)|destruct (lin3ya0_z_xh1_reg.rootW_ok k _ K D) as (V & P & _)];exact (conj V P). }
 clear Dt. destruct VP as (V & P64). assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A0;lia).
 pose proof (scale_ok k) as EX. pose proof (final_ok k (pC t) ltac:(clear - A0;lia) V) as EF.
 (* the stop *)
 assert (Sp:exists mm,StopOK (S n0) z mm /\ lin3ya3_z_xs4_parts.Vis n0 mm /\ (one n0 (pS t) (pQ t)=true -> mm=S (lastTurn k))).
 { destruct (one n0 (pS t) (pQ t)) eqn:O.
   - destruct (proj2 Os n0 z Kz Z1 P64 _ _ O) as (VQ & Sk). exists (S (lastTurn k)). split;[apply Sk;[fold k in VQ;fold k;clear - V VQ A;lia|exact Big]|]. split;[left;reflexivity|reflexivity].
   - destruct (proj2 Ts n0 z Kz Z1 P64 _ _ St) as (VQ & Sk). destruct (Sk ltac:(fold k in VQ;fold k;clear - V VQ A;lia)) as (Sk1 & Pos).
     exists (S (S (lastTurn k))). split;[exact Sk1|]. split;[right;exact (conj eq_refl Pos)|discriminate]. }
 destruct Sp as (mm & Sk & Vi & Vo).
 pose proof (Z.le_refl (Z.of_nat z+16)) as Zb.
 destruct (snd (pTwo t)) eqn:Kd.
 5:{ apply both in Pt. destruct Pt as (Pt & Rw). apply both in Pt. destruct Pt as (Pl & Ro).
   destruct (plain_root n0 z Kz P64 Big _ _ Pl Ro) as (R & _ & Lb & Rk).
   unfold zeroT2M in Rw. cbv zeta in Rw. do 2 (apply both in Rw;let A:=fresh "R" in destruct Rw as (Rw & A)). apply front_ok in Rw. rewrite rest_eq in R0.
   destruct (lin3ya3_z_exv_num.zero_facts_short k _ _ _ K EX EF R1) as (E2 & Zt & _ & Ch).
   pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
   exact (lin3ya3_z_xs4_product.product_level n0 z mm R _ Kz Sk (Rk mm Vi) (lin3ya3_z_xs4_tails.zero_entry n0 z Kz R _ _ _ _ _ EX E2 Zt Tp R0 Z1 Zb Lb)
     (lin3ya3_z_xs4_four.zero_rows_free n0 z Kz Z1 (lin3xs4_product.rF R) _ _ _ _ _ EX E2 Zt R0 Rw) src Start Nx). }
 all:apply both in Pt;destruct Pt as (Pt & Tl);destruct (plainR (pR t)) eqn:Pl;
  [apply both in Pt;destruct Pt as (Ro & Se);destruct (plain_root n0 z Kz P64 Big _ _ Pl Ro) as (R & La & _ & Rk);
   destruct (sec_ok n0 z Kz Z1 _ _ _ EF Se) as (E2 & w2 & S2 & So);destruct (tail_ok n0 z Kz _ _ _ E2 Tl) as (T1 & T2);
   exact (lin3ya3_z_xs4_parts.parts_level n0 z Kz Z1 Zb mm R _ w2 _ _ Sk (Rk mm) La S2 (So _) T1 T2 src Start Nx)|].
 all:unfold occM,occOne,occThreeM in Pt;destruct (pC t mod 4=?1)%Z eqn:M1;
  [pose proof (mod_nat k (pC t) 1 V M1) as M;apply both in Pt;destruct Pt as (Se & Ro);destruct (sec_ok n0 z Kz Z1 _ _ _ EF Se) as (E2 & w2 & S2 & So);destruct (tail_ok n0 z Kz _ _ _ E2 Tl) as (T1 & T2);
   pose proof (lin3xs4_rows.second_law_one n0 w2 (c12 n0 Big) ltac:(fold k;rewrite M;discriminate) S2) as S3;
   destruct (rootT k (pR t) (pC t)) eqn:Rt;
   [destruct (occ_one_root n0 z Kz Z1 P64 Big _ _ Ro Rt M) as (R & La & Ef & Rk);
    exact (lin3ya3_z_xs4_parts.parts_level n0 z Kz Z1 Zb mm R _ w2 _ _ Sk (Rk mm) La S3 (So _) T1 T2 src Start Nx)
   |apply both in Ro;destruct Ro as (Ro & Rw);apply both in Ro;destruct Ro as (On & _);rewrite (Vo On) in Sk;
    destruct (occ_wide_root n0 z Kz Z1 P64 Big _ Rw M) as (R & La & Ef & Rk);
    exact (lin3ya3_z_xs4_parts.parts_level n0 z Kz Z1 Zb _ R _ w2 _ _ Sk (fun _=>Rk) La S3 (So _) T1 T2 src Start Nx)]|].
 all:do 4 (apply both in Pt;let A:=fresh "B" in destruct Pt as (Pt & A));try discriminate B2.
 pose proof (mod_nat k (pC t) 3 V Pt) as M.
 destruct (sec_free n0 z Kz Z1 P64 Big _ _ _ _ B1 B0 EF M B) as (E2 & Tw & S2 & So). destruct (tail_ok n0 z Kz _ _ _ E2 Tl) as (T1 & T2).
 destruct (occ_three_root n0 z Kz Z1 P64 Big _ _ B1 B0 M Tw) as (R & La & Ef & Rk).
 rewrite <-Ef in So.
 exact (lin3ya3_z_xs4_parts.parts_level n0 z Kz Z1 Zb mm R _ _ _ _ Sk (Rk mm) La S2 So T1 T2 src Start Nx).
Qed.
(* a wider stop test accepts more *)
Lemma parts_one n0 z t : partsM n0 z false t=true -> partsM n0 z true t=true.
Proof.
 unfold partsM. cbv zeta. destruct (snd (pTwo t));try exact (fun H=>H);intro H;apply both in H;destruct H as (H & T);apply andb_true_intro;(split;[|exact T]);
 revert H;unfold headM,occM,occOne;destruct (plainR (pR t));try exact (fun H=>H);destruct (pC t mod 4=?1)%Z;try exact (fun H=>H);intro H;apply both in H;destruct H as (A & B);apply andb_true_intro;(split;[exact A|]);
 destruct (rootT _ (pR t) (pC t));[exact B|discriminate B|exact B|discriminate B|exact B|discriminate B|exact B|discriminate B].
Qed.
Theorem prod_keep one two one' two' n0 z t : (forall s Q,one n0 s Q=true -> one' n0 s Q=true) -> (forall s Q,two n0 s Q=true -> two' n0 s Q=true) ->
 prodG one two n0 z t=true -> prodG one' two' n0 z t=true.
Proof.
 intros A B H. unfold prodG in H|-*. cbv zeta in H|-*. apply both in H. destruct H as (N & H). rewrite N. apply both in H. destruct H as (S & P).
 destruct (one n0 (pS t) (pQ t)) eqn:O.
 - rewrite (A _ _ O). exact P.
 - destruct (one' n0 (pS t) (pQ t));[exact (parts_one _ _ _ P)|]. rewrite (B _ _ S). exact P.
Qed.
(* INSTANCES: the stops of lin3xs4, and the pinch's lean CrossOne stop at an odd number of turns (lin3xt4) *)
Theorem one_sound : oneSound oneStop.
Proof.
 split;[|exact one_stop]. intros n0 s Q H E. unfold oneStop,goneStop,m2,m3,lin3ex4_pass.stopR in H. cbv zeta in H. rewrite E in H. cbn [Nat.eqb] in H. destruct (bandK s);cbn in H;discriminate H.
Qed.
Theorem two_sound : twoSound twoStop.
Proof.
 split;[|exact two_stop]. intros n0 s Q H E. unfold twoStop,m2,m3 in H. cbv zeta in H. rewrite E in H. cbn [Nat.eqb] in H. destruct (bandK s);cbn in H;discriminate H.
Qed.
Definition oddS : stopTest := fun n0 _ Q => lin3xt4_reg.mod8T (level (S n0)) &&& lin3ya3_z_xt4_reg.oneOddT (level (S n0)) Q.
Theorem odd_sound : oneSound oddS.
Proof.
 split.
 - intros n0 s Q H. unfold oddS in H. apply both in H. destruct H as (M & _). destruct (lin3xt4_reg.mod8_ok _ M) as (_ & M4). rewrite M4. discriminate.
 - intros n0 z Kz Z1 P64 s Q H. unfold oddS in H. apply both in H. destruct H as (M & T). destruct (lin3xt4_reg.mod8_ok _ M) as (M8 & M4). assert (K:7<=level (S n0)) by (clear - Kz;lia).
   destruct (lin3ya3_z_xt4_reg.one_odd_ok _ Q K T) as (VQ & Od). split;[exact VQ|]. intros _ _.
   destruct (lin3ya3_oddpass.one_odd_pass n0 z Kz Z1 P64 M4 (lin3xt4_reg.turns_odd (S n0) M8 K) Od) as (Me & fr & qe & h & A & B). exact (lin3ya3_z_xs4_more.ok_one (S n0) z Me fr qe h A B).
Qed.
(* the MergeFour stop with a full merge, 75/11 < R <= 160 (lin3xs8), pinch and fold: marker 0 gone (one visit) or present (two visits) *)
Definition fullS : stopTest := fun n0 _ Q => let k:=level (S n0) in (if m2 k then true else m3 k) &&& lin3ya3_z_xs8_test.fullT k Q &&& lin3ya0_z_xf5_kid.overT k Q.
Definition fullL : stopTest := fun n0 _ Q => let k:=level (S n0) in (if m2 k then true else m3 k) &&& lin3ya3_z_xs8_test.fullT k Q &&& lin3ya0_z_y03_gap.liftT k Q.
Lemma route_not n0 : (if m2 (level (S n0)) then true else m3 (level (S n0)))=true -> level (S n0) mod 4<>0.
Proof. intros H E. unfold m2,m3 in H. rewrite E in H. discriminate H. Qed.
Theorem full_sound : oneSound fullS.
Proof.
 split.
 - intros n0 s Q H. unfold fullS in H. cbv zeta in H. apply both in H. destruct H as (H & _). apply both in H. destruct H as (R & _). exact (route_not n0 R).
 - intros n0 z Kz Z1 P64 s Q H. unfold fullS in H. cbv zeta in H. apply both in H. destruct H as (H & Ov). apply both in H. destruct H as (R & F). assert (K:7<=level (S n0)) by (clear - Kz;lia).
   destruct (lin3ya3_z_xs8_test.full_ok _ Q K F) as (VQ & W). split;[exact VQ|]. intros Cq Big.
   exact (lin3ya3_z_xs8_stop.ok_full_gone n0 z Kz Z1 P64 (lin3xs4_reg.route_ok n0 R) W Cq Big (lin3ya0_z_xf5_kid.over_ok _ Q K P64 ltac:(clear - VQ Cq;lia) VQ Ov)).
Qed.
Theorem lift_sound : twoSound fullL.
Proof.
 split.
 - intros n0 s Q H. unfold fullL in H. cbv zeta in H. apply both in H. destruct H as (H & _). apply both in H. destruct H as (R & _). exact (route_not n0 R).
 - intros n0 z Kz Z1 P64 s Q H. unfold fullL in H. cbv zeta in H. apply both in H. destruct H as (H & Lt). apply both in H. destruct H as (R & F). assert (K:7<=level (S n0)) by (clear - Kz;lia).
   destruct (lin3ya3_z_xs8_test.full_ok _ Q K F) as (VQ & W). split;[exact VQ|]. intros Cq. pose proof (lin3ya0_z_y03_gap.lift_ok _ Q K P64 VQ Lt) as Pos. split;[|exact Pos].
   exact (lin3ya3_z_xs8_stop.ok_full n0 z Kz Z1 (lin3xs4_reg.route_ok n0 R) W Cq Pos).
Qed.
(* on stored tables, as a branch for orR *)
Definition prodAnyG (one two:stopTest) (n0 z:nat) (t:lin3xh0_reg.anyLevel) : bool :=
 match t with lin3xh0_reg.Reg r => prodG one two n0 z (lin3xs4_over.prodOf r) | lin3xh0_reg.Uni r => prodG one two n0 z (lin3xs4_over.prodOfU r) | _ => false end.
Theorem anyG_reg one two : oneSound one -> twoSound two -> regSoundF (prodAnyG one two).
Proof. intros A B n0 z t src St En T _. destruct t as [r|r|r];cbn [prodAnyG] in T;[|discriminate T|];exact (prod_step one two A B n0 z _ src St En T). Qed.
Theorem anyG_kid one two : oneSound one -> twoSound two -> kidSoundF (prodAnyG one two).
Proof. intros A B n0 z t src St En T M. exfalso. destruct t as [r|r|r];cbn [prodAnyG] in T;[|discriminate T|];exact (prod_route one two n0 z _ A B T M). Qed.
Theorem anyG_keep one two one' two' n0 z t : (forall s Q,one n0 s Q=true -> one' n0 s Q=true) -> (forall s Q,two n0 s Q=true -> two' n0 s Q=true) ->
 prodAnyG one two n0 z t=true -> prodAnyG one' two' n0 z t=true.
Proof. intros A B H. destruct t as [r|r|r];cbn [prodAnyG] in *;[|discriminate H|];exact (prod_keep one two one' two' n0 z _ A B H). Qed.
Definition oneAll : stopTest := orS oddS (orS oneStop fullS).
Definition twoAll : stopTest := orS twoStop fullL.
Theorem oneAll_sound : oneSound oneAll. Proof. exact (orS_one _ _ odd_sound (orS_one _ _ one_sound full_sound)). Qed.
Theorem twoAll_sound : twoSound twoAll. Proof. exact (orS_two _ _ two_sound lift_sound). Qed.
Definition prodT : nat->nat->lin3xh0_reg.anyLevel->bool := prodAnyG oneAll twoAll.
Theorem prodT_reg : regSoundF prodT. Proof. exact (anyG_reg _ _ oneAll_sound twoAll_sound). Qed.
Theorem prodT_kid : kidSoundF prodT. Proof. exact (anyG_kid _ _ oneAll_sound twoAll_sound). Qed.
(* what the product with the old stops only accepted, prodT accepts *)
Theorem prodT_keep n0 z t : prodAnyG oneStop twoStop n0 z t=true -> prodT n0 z t=true.
Proof. apply anyG_keep;intros s Q H;[exact (orS_keep _ _ _ _ _ (orS_new _ _ _ _ _ H))|exact (orS_new _ _ _ _ _ H)]. Qed.
End WidthS.
