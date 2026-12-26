From BusyCoq Require BB62 TM.
From L3 Require lin3i22_rear lin3v05_end lin3x32_frame lin3xd8_reg lin3xm8_reg lin3xs3_reg lin3exv_reg lin3xs4_reg lin3xs4_over lin3xs4_kid lin3xs9_reg lin3xt7_reg lin3xt1_kid lin3xu1_four lin3xu1_kid.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast lin3xe2_reg lin3xh0_reg.
From L3 Require Export lin3xu1_prod.
Local Open Scope nat_scope.
(* lin3xu1_reg (work/lin3xu1/gen_reg.py): SIXTH MERGE, regular and child, on the product form.  n0 = level - 5, z = level - 7; table type lin3xh0_reg.anyLevel, unchanged.
   sixOver old = prodLast (kidLast (lin3exv_reg.fourOver (lin3xt7_reg.stripOver (lin3xt1_kid.hgOver old)))), allM6 = sixOver lin3xs3_reg.allR9: FOUR's branches, STRIPS' branches, lin3xt1's child High root at C = 3, then the old checker, and only when these refuse the CHILD PRODUCT (lin3xu1_kid.kidProdM: lin3xs4's product, lin3xs9's First root without the gap test, lin3xt6's CrossThree lean stop) and the REGULAR PRODUCT (lin3xu1_four.prodLevelM, FOUR's row parts inside).
   ORDER: every order is sound (each combinator takes any sound checker).  The products stand LAST so that a table an old branch accepts never evaluates them; lin3xs4_over.prodOver has the product first.
   Only case splits into the parts' own theorems; no new mathematics. *)
Notation regSound := lin3xm8_reg.regSound.
Notation kidSound := lin3xm8_reg.kidSound.
(* the child product on stored tables *)
Definition kidAny (n0 z:nat) (t:anyLevel) : bool := match t with Reg r => lin3xu1_kid.kidProdM n0 z r | _ => false end.
Lemma kid_route n0 z t : kidAny n0 z t=true -> level (S n0) mod 4=0.
Proof. intro H. destruct t as [r|r|r];cbn [kidAny] in H;try discriminate H. unfold lin3xu1_kid.kidProdM in H. cbv zeta in H. do 5 (apply both in H;destruct H as (H & _)). exact (proj1 (Nat.eqb_eq _ _) H). Qed.
Theorem kid_any_step n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> kidAny n0 z t=true -> exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof. intros Start Nx H. destruct t as [r|r|r];cbn [kidAny] in H;try discriminate H. exact (lin3xu1_kid.kid_step_M n0 z r src Start Nx H). Qed.
(* THE COMBINATORS: over ANY sound checker, tried only after it refuses *)
Definition prodLast (old:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool := if old n0 z t then true else prodAnyM n0 z t.
Definition kidLast (old:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool := if old n0 z t then true else kidAny n0 z t.
Theorem prod_last_level old : regSound old -> regSound (prodLast old).
Proof. intros Old n0 z t src Start Nx H M. unfold prodLast in H. destruct (old n0 z t) eqn:E;[exact (Old _ _ _ src Start Nx E M)|exact (any_stepM n0 z t src Start Nx H)]. Qed.
Theorem prod_last_line old : kidSound old -> kidSound (prodLast old).
Proof. intros Old n0 z t src Start Nx H M. unfold prodLast in H. destruct (old n0 z t) eqn:E;[exact (Old _ _ _ src Start Nx E M)|destruct (any_routeM n0 z t H M)]. Qed.
Theorem prod_last_keep old n0 z t : old n0 z t=true -> prodLast old n0 z t=true.
Proof. intro H. unfold prodLast. rewrite H. reflexivity. Qed.
Theorem prod_last_new old n0 z t : prodAnyM n0 z t=true -> prodLast old n0 z t=true.
Proof. intro H. unfold prodLast. destruct (old n0 z t);[reflexivity|exact H]. Qed.
Theorem kid_last_level old : regSound old -> regSound (kidLast old).
Proof. intros Old n0 z t src Start Nx H M. unfold kidLast in H. destruct (old n0 z t) eqn:E;[exact (Old _ _ _ src Start Nx E M)|destruct (M (kid_route n0 z t H))]. Qed.
Theorem kid_last_line old : kidSound old -> kidSound (kidLast old).
Proof. intros Old n0 z t src Start Nx H M. unfold kidLast in H. destruct (old n0 z t) eqn:E;[exact (Old _ _ _ src Start Nx E M)|exact (kid_any_step n0 z t src Start Nx H)]. Qed.
Theorem kid_last_keep old n0 z t : old n0 z t=true -> kidLast old n0 z t=true.
Proof. intro H. unfold kidLast. rewrite H. reflexivity. Qed.
Theorem kid_last_new old n0 z t : kidAny n0 z t=true -> kidLast old n0 z t=true.
Proof. intro H. unfold kidLast. destruct (old n0 z t);[reflexivity|exact H]. Qed.
(* THE SIXTH MERGE *)
Definition sixOver (old:nat->nat->anyLevel->bool) : nat->nat->anyLevel->bool := prodLast (kidLast (lin3exv_reg.fourOver (lin3xt7_reg.stripOver (lin3xt1_kid.hgOver old)))).
Theorem six_over_level old : regSound old -> regSound (sixOver old).
Proof. intro Old. exact (prod_last_level _ (kid_last_level _ (lin3exv_reg.four_over_level _ (lin3xt7_reg.strip_over_level _ (lin3xt1_kid.hg_over_level _ Old))))). Qed.
Theorem six_over_line old : kidSound old -> kidSound (sixOver old).
Proof. intro Old. exact (prod_last_line _ (kid_last_line _ (lin3exv_reg.four_over_line _ (lin3xt7_reg.strip_over_line _ (lin3xt1_kid.hg_over_line _ Old))))). Qed.
Theorem six_over_four old n0 z t : lin3exv_reg.fourOver (lin3xt7_reg.stripOver (lin3xt1_kid.hgOver old)) n0 z t=true -> sixOver old n0 z t=true.
Proof. intro H. exact (prod_last_keep _ n0 z t (kid_last_keep _ n0 z t H)). Qed.
Theorem six_over_strip old n0 z t : lin3xt7_reg.stripOver (lin3xt1_kid.hgOver old) n0 z t=true -> sixOver old n0 z t=true.
Proof. intro H. exact (six_over_four old n0 z t (lin3exv_reg.four_over_keep _ n0 z t H)). Qed.
Theorem six_over_keep old n0 z t : old n0 z t=true -> sixOver old n0 z t=true.
Proof. intro H. exact (six_over_strip old n0 z t (lin3xt7_reg.strip_over_keep _ n0 z t (lin3xt1_kid.hg_over_keep _ n0 z t H))). Qed.
Definition allM6 : nat->nat->anyLevel->bool := sixOver lin3xs3_reg.allR9.
Theorem all_levelM6 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allM6 n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof. exact (six_over_level _ lin3xs3_reg.all_levelR9 n0 z t src). Qed.
Theorem all_lineM6 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> allM6 n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof. exact (six_over_line _ lin3xs3_reg.all_lineR9 n0 z t src). Qed.
(* KEEP: no side condition *)
Theorem keep_allR10 n0 z t : lin3xt1_kid.allR10 n0 z t=true -> allM6 n0 z t=true.
Proof. intro H. exact (six_over_strip _ n0 z t (lin3xt7_reg.strip_over_keep _ n0 z t H)). Qed.
Theorem keep_kidHG n0 z r : lin3xt1_kid.kidHG n0 z r=true -> allM6 n0 z (Reg r)=true.
Proof. intro H. apply keep_allR10. unfold lin3xt1_kid.allR10,lin3xt1_kid.hgOver. rewrite H. reflexivity. Qed.
Theorem keep_strip n0 z t : lin3xt7_reg.stripOver lin3xs3_reg.allR9 n0 z t=true -> allM6 n0 z t=true.
Proof.
 intro H. apply six_over_strip. unfold lin3xt7_reg.stripOver in *. destruct t as [r|r|r];[|exact H|exact H].
 destruct (lin3xt7_reg.occAnyT n0 z r);[reflexivity|]. destruct (lin3xt7_reg.fullRootT n0 z r);[reflexivity|exact (lin3xt1_kid.hg_over_keep _ n0 z _ H)].
Qed.
Theorem keep_four n0 z t : lin3exv_reg.fourOver lin3xs3_reg.allR9 n0 z t=true -> allM6 n0 z t=true.
Proof.
 intro H. apply six_over_four. unfold lin3exv_reg.fourOver in *. destruct t as [r|r|r];[|exact H|exact H].
 destruct (lin3exv_reg.occThreeT n0 z r);[reflexivity|]. destruct (lin3exv_reg.zeroLevelS n0 z r);[reflexivity|]. destruct (lin3exv_reg.kidS n0 z r);[reflexivity|exact (lin3xt7_reg.strip_over_keep _ n0 z _ (lin3xt1_kid.hg_over_keep _ n0 z _ H))].
Qed.
Theorem keep_occAny n0 z r : lin3xt7_reg.occAnyT n0 z r=true -> allM6 n0 z (Reg r)=true.
Proof. intro H. apply keep_strip. unfold lin3xt7_reg.stripOver. rewrite H. reflexivity. Qed.
Theorem keep_fullRoot n0 z r : lin3xt7_reg.fullRootT n0 z r=true -> allM6 n0 z (Reg r)=true.
Proof. intro H. apply keep_strip. unfold lin3xt7_reg.stripOver. rewrite H. destruct (lin3xt7_reg.occAnyT n0 z r);reflexivity. Qed.
Theorem keep_allR9 n0 z t : lin3xs3_reg.allR9 n0 z t=true -> allM6 n0 z t=true.
Proof. intro H. exact (keep_four n0 z t (lin3exv_reg.four_over_keep _ n0 z t H)). Qed.
Theorem keep_allR n0 z r : lin3xd8_reg.allR n0 z r=true -> allM6 n0 z (Reg r)=true.
Proof. intro H. exact (keep_allR9 n0 z _ (lin3xs3_reg.keep_allR n0 z r H)). Qed.
Theorem keep_occThree n0 z r : lin3exv_reg.occThreeT n0 z r=true -> allM6 n0 z (Reg r)=true.
Proof. intro H. apply keep_four. unfold lin3exv_reg.fourOver. rewrite H. reflexivity. Qed.
Theorem keep_zeroS n0 z r : lin3exv_reg.zeroLevelS n0 z r=true -> allM6 n0 z (Reg r)=true.
Proof. intro H. apply keep_four. unfold lin3exv_reg.fourOver. rewrite H. destruct (lin3exv_reg.occThreeT n0 z r);reflexivity. Qed.
Theorem keep_kidS n0 z r : lin3exv_reg.kidS n0 z r=true -> allM6 n0 z (Reg r)=true.
Proof. intro H. apply keep_four. unfold lin3exv_reg.fourOver. rewrite H. destruct (lin3exv_reg.occThreeT n0 z r);[reflexivity|]. destruct (lin3exv_reg.zeroLevelS n0 z r);reflexivity. Qed.
Theorem keep_kidM n0 z r : lin3xu1_kid.kidProdM n0 z r=true -> allM6 n0 z (Reg r)=true.
Proof. intro H. exact (prod_last_keep _ n0 z _ (kid_last_new _ n0 z (Reg r) H)). Qed.
Theorem keep_kidProd n0 z r : lin3xs4_kid.kidProdT n0 z r=true -> allM6 n0 z (Reg r)=true.
Proof. intro H. exact (keep_kidM n0 z r (lin3xu1_kid.keep_kid n0 z r H)). Qed.
Theorem keep_firstT n0 z r : lin3xs9_reg.firstT n0 z r=true -> allM6 n0 z (Reg r)=true.
Proof. intro H. exact (keep_kidM n0 z r (lin3xu1_kid.keep_first n0 z r H)). Qed.
Theorem keep_prodM n0 z t : prodAnyM n0 z t=true -> allM6 n0 z t=true.
Proof. exact (prod_last_new _ n0 z t). Qed.
Theorem keep_prodT n0 z t : lin3xs4_over.prodAny n0 z t=true -> allM6 n0 z t=true.
Proof. intro H. exact (keep_prodM n0 z t (keep_prodAny n0 z t H)). Qed.
(* the order named in the ledger, product first, accepts nothing more *)
Theorem keep_prodOver n0 z t : lin3xs4_over.prodOver (lin3exv_reg.fourOver lin3xs3_reg.allR9) n0 z t=true -> allM6 n0 z t=true.
Proof. intro H. unfold lin3xs4_over.prodOver in H. destruct (lin3xs4_over.prodAny n0 z t) eqn:E;[exact (keep_prodT n0 z t E)|exact (keep_four n0 z t H)]. Qed.
