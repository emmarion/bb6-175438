(* lin3ya1_wide (stage lin3ya1, by hand): THE PRODUCT WITH THE ROOT TESTS WITHOUT AN INNER EDGE.
   lin3xt7's two root tests (rootFullT: toll paid at (C+1)/2, for First, FirstOdd and Extra; rootOccT: contact under 4 X at C = 3 mod 4, for Low, Mid and High) were tied to pinch / fold stops of stopR and to row two Paid.
   Here they are root tests of the PRODUCT: every stop test of the product, every row test the root class allows.  One stop evaluation; no margin test (lin3xv1_margin).
   prodW one two contains prodG one two for sound stops.  No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
From L3 Require lin3xs4_over lin3xh0_reg lin3xv1_margin lin3ya8_z_xt7_root lin3e83_law lin3e671_law lin3e668_law lin3e699_guard.
From L3 Require Import lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level.
From L3 Require Import lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3ya3_z_xe2_num lin3xs4_reg lin3ya3_z_xs4_reg lin3xu1_four lin3ya3_z_xu1_four lin3ya0_free lin3ya1_cond lin3ya1_parts lin3ya1_tests lin3ya1_roots lin3ya3_prod.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition rowsW (k z:nat) (F:Z) (t:ProdLevel) : bool := match snd (pTwo t) with SZero => zeroT2M k z (scaleT k) F (fst (pTwo t)) (pRows t)
 | _ => secT k (scaleT k) F (fst (pTwo t)) (snd (pTwo t)) &&& tailT k z (scaleT k) (fst (pTwo t)) (secF (fst (pTwo t)) (snd (pTwo t))) (pRows t) end.
Definition wideP (n0 z:nat) (t:ProdLevel) : bool := let k:=level (S n0) in let F:=((pC t-12)/4)%Z in
 if lin3ya8_z_xt7_root.rootFullT k (pC t) then rowsW k z F t else (pC t mod 4=?3)%Z &&& (match snd (pTwo t) with SPaid => true | _ => false end) &&& lin3ya8_z_xt7_root.rootOccT k (pC t) &&& rowsW k z F t.
Theorem wide_good n0 z t : numC (level (S n0)) z t=true -> wideP n0 z t=true -> stopC n0 z -> regGood n0 z.
Proof.
 intros N H (mm & Sk). destruct (num_facts _ _ _ N) as (Kz & Z1 & A0). assert (K:7<=level (S n0)) by (clear - Kz;lia).
 pose proof (stop_vis n0 z mm Sk) as Vi. exists mm. split;[exact Sk|]. split;[exact Vi|]. unfold wideP in H. cbv zeta in H. destruct (lin3ya8_z_xt7_root.rootFullT (level (S n0)) (pC t)) eqn:Rf.
 - destruct (lin3ya8_z_xt7_root.root_full_ok _ _ K Rf) as (V & _ & RP). pose proof (final_ok _ (pC t) ltac:(clear - A0;lia) V) as EF.
   assert (Pl:rootPlain n0 z) by (destruct RP as [RP|RP];[exact (plain_of n0 z Kz Z1 First eq_refl RP)|exact (plain_of n0 z Kz Z1 Extra eq_refl RP)]).
   assert (Rw:rowsPlain n0 z).
   { unfold rowsW in H. destruct (snd (pTwo t)) eqn:Kd;[left|left|left|left|right;exact (rows_zero n0 z Kz Z1 _ _ _ EF H)];
     (apply (rows_plain n0 z Kz Z1 _ t EF);unfold secTail;rewrite Kd;exact H). }
   destruct Pl as ((f & Rc) & Rb). destruct Rw as [Rw|Rw];[left|right;exact (conj (Rb mm Vi) Rw)]. do 2 eexists. exact (conj (Rc mm Vi) (Rw f)).
 - do 3 (apply both in H;let A:=fresh "R" in destruct H as (H & A)). destruct (lin3ya8_z_xt7_root.root_occ_ok _ _ K R0) as (V & _ & RP). pose proof (final_ok _ (pC t) ltac:(clear - A0;lia) V) as EF.
   pose proof (mod_nat _ (pC t) 3 V H) as M.
   assert (T:secTail n0 z ((pC t-12)/4)%Z t=true) by (unfold rowsW in R;unfold secTail;destruct (snd (pTwo t));try discriminate R1;exact R).
   destruct (rows_odd3 n0 z Kz Z1 _ t EF M RP R1 T) as (Ro & Rw). left. do 2 eexists. exact (conj (Ro mm Vi) Rw).
Qed.
Definition prodW (one two:stopTest) (n0 z:nat) (t:ProdLevel) : bool := numC (level (S n0)) z t &&&
 let o:=one n0 (pS t) (pQ t) in (if o then true else two n0 (pS t) (pQ t)) &&& (if partsM n0 z o t then true else wideP n0 z t).
Lemma wide_date n0 z t : 7<=level (S n0) -> wideP n0 z t=true -> Z.of_nat (rootDate (level (S n0)))=pC t /\ (64<=lin3e83_law.pK (level (S n0)))%Z.
Proof.
 intros K H. unfold wideP in H. cbv zeta in H. destruct (lin3ya8_z_xt7_root.rootFullT (level (S n0)) (pC t)) eqn:Rf.
 - destruct (lin3ya8_z_xt7_root.root_full_ok _ _ K Rf) as (V & P & _). exact (conj V P).
 - do 3 (apply both in H;let A:=fresh "R" in destruct H as (H & A)). destruct (lin3ya8_z_xt7_root.root_occ_ok _ _ K R0) as (V & P & _). exact (conj V P).
Qed.
Theorem prodW_keep one two n0 z t : oneSound one -> twoSound two -> prodG one two n0 z t=true -> prodW one two n0 z t=true.
Proof.
 intros Os Ts H. rewrite <-(prodF_eq one two n0 z t Os Ts) in H. unfold prodF in H. unfold prodW. cbv zeta in H|-*. apply both in H. destruct H as (N & H). apply both in H. destruct H as (S & P). rewrite N,S,P. reflexivity.
Qed.
Theorem prodW_good one two n0 z t : oneSound one -> twoSound two -> prodW one two n0 z t=true -> regGood n0 z.
Proof.
 intros Os Ts H. unfold prodW in H. cbv zeta in H. apply both in H. destruct H as (N & H). apply both in H. destruct H as (St & Pt).
 destruct (partsM n0 z (one n0 (pS t) (pQ t)) t) eqn:P;[apply (prod_good one two n0 z t Os Ts);rewrite <-(prodF_eq one two n0 z t Os Ts);unfold prodF;cbv zeta;rewrite N,St,P;reflexivity|].
 destruct (num_facts _ _ _ N) as (Kz & Z1 & A0). assert (K:7<=level (S n0)) by (clear - Kz;lia). destruct (wide_date _ _ _ K Pt) as (V & P64).
 pose proof (lin3xv1_margin.root_margin4 _ K) as Mg. assert (Cq:rootDate (level (S n0))<lastTurn (level (S n0))) by (clear - Mg;lia).
 assert (Big:2*(8*level (S n0)+64)<=rootDate (level (S n0))) by (clear - V A0;lia).
 apply (wide_good n0 z t N Pt). destruct (one n0 (pS t) (pQ t)) eqn:O.
 - destruct (proj2 Os n0 z Kz Z1 P64 _ _ O) as (_ & Sk). eexists. exact (Sk Cq Big).
 - destruct (proj2 Ts n0 z Kz Z1 P64 _ _ St) as (_ & Sk). eexists. exact (proj1 (Sk Cq)).
Qed.
Lemma prodW_route one two n0 z t : oneSound one -> twoSound two -> prodW one two n0 z t=true -> level (S n0) mod 4<>0.
Proof.
 intros (A & _) (B & _) H. unfold prodW in H. cbv zeta in H. apply both in H. destruct H as (_ & H). apply both in H. destruct H as (H & _).
 destruct (one n0 (pS t) (pQ t)) eqn:O;[exact (A _ _ _ O)|exact (B _ _ _ H)].
Qed.
Definition prodAnyW (one two:stopTest) (n0 z:nat) (t:lin3xh0_reg.anyLevel) : bool :=
 match t with lin3xh0_reg.Reg r => prodW one two n0 z (lin3xs4_over.prodOf r) | lin3xh0_reg.Uni r => prodW one two n0 z (lin3xs4_over.prodOfU r) | _ => false end.
Theorem anyW_reg one two : oneSound one -> twoSound two -> regSoundF (prodAnyW one two).
Proof.
 intros A B n0 z t src St En T _.
 assert (G:exists r,prodW one two n0 z r=true) by (destruct t as [r|r|r];cbn [prodAnyW] in T;[|discriminate T|];eexists;exact T). destruct G as (r & G).
 pose proof G as N. unfold prodW in N. apply both in N. destruct N as (N & _). destruct (num_facts _ _ _ N) as (Kz & Z1 & _).
 exact (reg_parts_step n0 z Kz Z1 (prodW_good one two n0 z r A B G) src St En).
Qed.
Theorem anyW_kid one two : oneSound one -> twoSound two -> kidSoundF (prodAnyW one two).
Proof. intros A B n0 z t src St En T M. exfalso. destruct t as [r|r|r];cbn [prodAnyW] in T;[|discriminate T|];exact (prodW_route one two n0 z _ A B T M). Qed.
Theorem anyW_keep one two n0 z t : oneSound one -> twoSound two -> prodAnyG one two n0 z t=true -> prodAnyW one two n0 z t=true.
Proof. intros A B H. destruct t as [r|r|r];cbn [prodAnyG prodAnyW] in *;[|discriminate H|];exact (prodW_keep one two n0 z _ A B H). Qed.
(* the pinch and fold stops that carry no label of their own, whatever label the table has: oneStop at the label One *)
Definition freeS : stopTest := fun n0 _ Q => lin3ya3_z_xs4_reg.oneStop n0 One Q.
Theorem free_sound : oneSound freeS. Proof. split;[intros n0 s Q H;exact (proj1 one_sound n0 One Q H)|intros n0 z Kz Z1 P s Q H;exact (proj2 one_sound n0 z Kz Z1 P One Q H)]. Qed.
Definition oneW : stopTest := orS oneAll freeS.
Theorem oneW_sound : oneSound oneW. Proof. exact (orS_one _ _ oneAll_sound free_sound). Qed.
Definition prodTW : nat->nat->lin3xh0_reg.anyLevel->bool := prodAnyW oneW twoAll.
Theorem prodTW_reg : regSoundF prodTW. Proof. exact (anyW_reg _ _ oneW_sound twoAll_sound). Qed.
Theorem prodTW_kid : kidSoundF prodTW. Proof. exact (anyW_kid _ _ oneW_sound twoAll_sound). Qed.
Theorem prodTW_keep n0 z t : prodT n0 z t=true -> prodTW n0 z t=true.
Proof. intro H. apply (anyW_keep _ _ n0 z t oneW_sound twoAll_sound). exact (anyG_keep oneAll twoAll oneW twoAll n0 z t (fun s Q A=>orS_new _ _ _ _ _ A) (fun s Q A=>A) H). Qed.
End WidthS.
