(* lin3ya1_tests (stage lin3ya1, by hand): FROM THE TESTS OF THE BASE'S PRODUCT TO THE PART STATEMENTS of lin3ya1_parts.
   parts_good: root and row tests (partsM of lin3ya3) give the statements, for whatever stop.  So a table the product accepts satisfies the statement form (prod_good), and any stop theorem can stand in place of a stop test (free_stop).
   The margin C+3 <= Q is not tested: lin3xv1_margin.root_margin.  prodF = the product without that test; it accepts exactly the same tables (prodF_eq).  No level, no step bound. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Arith List ZArith Lia.
From L3 Require lin3xv1_margin lin3e786_test lin3ya3_z_exv_num lin3xs4_rows lin3ya3_z_xs4_tails lin3ya3_z_xs4_four lin3ya3_z_xs4_parts lin3ya3_z_xs4_stop lin3xs4_product lin3xs4_roots lin3ya0_z_xh1_reg lin3e83_law lin3e668_law lin3e671_law lin3e699_guard lin3ex4_pass lin3xs4_over lin3xh0_reg.
From L3 Require Import lin3r_rules lin3e221_loop lin3y03_num lin3ya0_z_y03_num lin3y03_level lin3xs6_z_y03_level lin3ya0_z_y03_level lin3w48_fast lin3xs6_z_w48_fast lin3ya0_z_w48_fast.
From L3 Require Import lin3xe2_num lin3xs6_z_xe2_num lin3ya0_z_xe2_num lin3ya3_z_xe2_num lin3xs4_reg lin3ya3_z_xs4_reg lin3xu1_four lin3ya3_z_xu1_four lin3ya0_free lin3ya1_cond lin3ya1_parts lin3ya3_prod.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation StopOK := lin3ya3_z_xs4_stop.StopOK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Definition numC (k z:nat) (t:ProdLevel) : bool := Nat.eqb k (z+7) &&& Nat.leb 1 z &&& (2*(8*Z.of_nat k+64)<=?pC t)%Z.
Lemma num_facts k z t : numC k z t=true -> k=z+7 /\ 1<=z /\ (2*(8*Z.of_nat k+64)<=pC t)%Z.
Proof. intro H. unfold numC in H. do 2 (apply both in H;let A:=fresh "A" in destruct H as (H & A)). apply Nat.eqb_eq in H. apply Nat.leb_le in A0. apply Z.leb_le in A. exact (conj H (conj A0 A)). Qed.
Lemma parts_date n0 z o t : 7<=level (S n0) -> partsM n0 z o t=true -> Z.of_nat (rootDate (level (S n0)))=pC t /\ (64<=lin3e83_law.pK (level (S n0)))%Z.
Proof.
 intros K Pt. unfold partsM,zeroPartM,headM in Pt. cbv zeta in Pt. set (k:=level (S n0)) in *.
 assert (Dt:exists r,rootT k r (pC t)=true \/ lin3ya0_z_xh1_reg.rootW k (pC t)=true).
 { destruct (snd (pTwo t)) eqn:Kd;
   try (apply both in Pt;destruct Pt as (Pt & _);destruct (plainR (pR t));[apply both in Pt;destruct Pt as (Pt & _);exists (pR t);left;exact Pt|];
     unfold occM,occOne,occThreeM in Pt;destruct (pC t mod 4=?1)%Z;[apply both in Pt;destruct Pt as (_ & Pt);destruct (rootT k (pR t) (pC t)) eqn:Rt;[exists (pR t);left;exact Rt|apply both in Pt;destruct Pt as (_ & Pt);exists High;right;exact Pt]
      |apply both in Pt;destruct Pt as (Pt & _);apply both in Pt;destruct Pt as (_ & Pt);exists (pR t);left;exact Pt]).
   apply both in Pt. destruct Pt as (Pt & _). apply both in Pt. destruct Pt as (_ & Pt). exists (pR t). left. exact Pt. }
 destruct Dt as (r & [D|D]);[destruct (root_ok k r _ K D) as (V & P & _)|destruct (lin3ya0_z_xh1_reg.rootW_ok k _ K D) as (V & P & _)];exact (conj V P).
Qed.
(* o = false: every visit count; o = true: also the wide occupied root, which is walked at one visit only (coupling K6) *)
Theorem parts_good n0 z o t mm : numC (level (S n0)) z t=true -> partsM n0 z o t=true -> StopOK (S n0) z mm -> (o=true -> mm=S (lastTurn (level (S n0)))) -> regGood n0 z.
Proof.
 intros H Pt Sk Vo. destruct (num_facts _ _ _ H) as (Kz & Z1 & A0). clear H. pose proof (stop_vis n0 z mm Sk) as Vi. exists mm. split;[exact Sk|]. split;[exact Vi|].
 assert (K:7<=level (S n0)) by (clear - Kz;lia). destruct (parts_date n0 z o t K Pt) as (V & P64).
 unfold partsM,zeroPartM,headM in Pt. cbv zeta in Pt. set (k:=level (S n0)) in *.
 assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A0;lia).
 pose proof (scale_ok k) as EX. pose proof (final_ok k (pC t) ltac:(clear - A0;lia) V) as EF.
 pose proof (Z.le_refl (Z.of_nat z+16)) as Zb.
 destruct (snd (pTwo t)) eqn:Kd.
 5:{ apply both in Pt. destruct Pt as (Pt & Rw). apply both in Pt. destruct Pt as (Pl & Ro).
   destruct (plain_root n0 z Kz P64 Big _ _ Pl Ro) as (R & _ & Lb & Rk).
   unfold zeroT2M in Rw. cbv zeta in Rw. do 2 (apply both in Rw;let A:=fresh "R" in destruct Rw as (Rw & A)). apply front_ok in Rw. rewrite rest_eq in R0.
   destruct (lin3ya3_z_exv_num.zero_facts_short k _ _ _ K EX EF R1) as (E2 & Zt & _ & Ch).
   pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp. right. split;[exists R;exact (conj Lb (Rk mm Vi))|]. eexists. split.
   - intros R' Lb'. exact (lin3ya3_z_xs4_tails.zero_entry n0 z Kz R' _ _ _ _ _ EX E2 Zt Tp R0 Z1 Zb Lb').
   - intro f. exact (lin3ya3_z_xs4_four.zero_rows_free n0 z Kz Z1 f _ _ _ _ _ EX E2 Zt R0 Rw). }
 all:left;apply both in Pt;destruct Pt as (Pt & Tl);destruct (plainR (pR t)) eqn:Pl;
  [apply both in Pt;destruct Pt as (Ro & Se);destruct (plain_root n0 z Kz P64 Big _ _ Pl Ro) as (R & La & _ & Rk);
   destruct (sec_ok n0 z Kz Z1 _ _ _ EF Se) as (E2 & w2 & S2 & So);destruct (tail_ok n0 z Kz _ _ _ E2 Tl) as (T1 & T2);
   do 2 eexists;split;[exact (old_rootC n0 z mm _ R Kz La (Rk mm Vi))|do 3 eexists;exact (conj S2 (conj (So _) (conj T1 T2)))]|].
 all:unfold occM,occOne,occThreeM in Pt;destruct (pC t mod 4=?1)%Z eqn:M1;
  [pose proof (mod_nat k (pC t) 1 V M1) as M;apply both in Pt;destruct Pt as (Se & Ro);destruct (sec_ok n0 z Kz Z1 _ _ _ EF Se) as (E2 & w2 & S2 & So);destruct (tail_ok n0 z Kz _ _ _ E2 Tl) as (T1 & T2);
   pose proof (lin3xs4_rows.second_law_one n0 w2 (c12 n0 Big) ltac:(fold k;rewrite M;discriminate) S2) as S3;
   destruct (rootT k (pR t) (pC t)) eqn:Rt;
   [destruct (occ_one_root n0 z Kz Z1 P64 Big _ _ Ro Rt M) as (R & La & Ef & Rk);
    do 2 eexists;split;[exact (old_rootC n0 z mm _ R Kz La (Rk mm Vi))|do 3 eexists;exact (conj S3 (conj (So _) (conj T1 T2)))]
   |apply both in Ro;destruct Ro as (Ro & Rw);apply both in Ro;destruct Ro as (On & _);
    destruct (occ_wide_root n0 z Kz Z1 P64 Big _ Rw M) as (R & La & Ef & Rk);fold k in Rk;rewrite <-(Vo On) in Rk;
    do 2 eexists;split;[exact (old_rootC n0 z mm _ R Kz La Rk)|do 3 eexists;exact (conj S3 (conj (So _) (conj T1 T2)))]]|].
 all:do 4 (apply both in Pt;let A:=fresh "B" in destruct Pt as (Pt & A));try discriminate B2.
 pose proof (mod_nat k (pC t) 3 V Pt) as M.
 destruct (sec_free n0 z Kz Z1 P64 Big _ _ _ _ B1 B0 EF M B) as (E2 & Tw & S2 & So). destruct (tail_ok n0 z Kz _ _ _ E2 Tl) as (T1 & T2).
 destruct (occ_three_root n0 z Kz Z1 P64 Big _ _ B1 B0 M Tw) as (R & La & Ef & Rk).
 rewrite <-Ef in So. do 2 eexists. split;[exact (old_rootC n0 z mm _ R Kz La (Rk mm Vi))|]. do 3 eexists. exact (conj S2 (conj So (conj T1 T2))).
Qed.
(* ANY STOP THEOREM in place of a stop test: root and row tests alone *)
Theorem free_stop n0 z t : numC (level (S n0)) z t=true -> partsM n0 z false t=true -> stopC n0 z -> regGood n0 z.
Proof. intros H Pt (mm & Sk). exact (parts_good n0 z false t mm H Pt Sk ltac:(discriminate)). Qed.
(* THE PRODUCT WITHOUT THE MARGIN TEST *)
Definition prodF (one two:stopTest) (n0 z:nat) (t:ProdLevel) : bool := numC (level (S n0)) z t &&&
 let o:=one n0 (pS t) (pQ t) in (if o then true else two n0 (pS t) (pQ t)) &&& partsM n0 z o t.
Theorem prodF_eq one two n0 z t : oneSound one -> twoSound two -> prodF one two n0 z t=prodG one two n0 z t.
Proof.
 intros Os Ts. unfold prodF,prodG,numF. cbv zeta. fold (numC (level (S n0)) z t). destruct (numC (level (S n0)) z t) eqn:N;[|reflexivity].
 destruct (Z.leb_spec (pC t+3) (pQ t)) as [L|L];[reflexivity|].
 destruct (num_facts _ _ _ N) as (Kz & Z1 & _). assert (K:7<=level (S n0)) by (clear - Kz;lia). pose proof (lin3xv1_margin.root_margin3 _ K) as Mg.
 destruct (one n0 (pS t) (pQ t)) eqn:O.
 - destruct (partsM n0 z true t) eqn:P;[exfalso|reflexivity]. destruct (parts_date _ _ _ _ K P) as (V & P64). destruct (proj2 Os n0 z Kz Z1 P64 _ _ O) as (VQ & _). clear - V VQ L Mg. lia.
 - destruct (two n0 (pS t) (pQ t)) eqn:T;[|reflexivity]. destruct (partsM n0 z false t) eqn:P;[exfalso|reflexivity]. destruct (parts_date _ _ _ _ K P) as (V & P64). destruct (proj2 Ts n0 z Kz Z1 P64 _ _ T) as (VQ & _). clear - V VQ L Mg. lia.
Qed.
(* a table the product accepts satisfies the statement form *)
Theorem prod_good one two n0 z t : oneSound one -> twoSound two -> prodG one two n0 z t=true -> regGood n0 z.
Proof.
 intros Os Ts H. rewrite <-(prodF_eq one two n0 z t Os Ts) in H. unfold prodF in H. cbv zeta in H. apply both in H. destruct H as (N & H). apply both in H. destruct H as (St & Pt).
 destruct (num_facts _ _ _ N) as (Kz & Z1 & A0). assert (K:7<=level (S n0)) by (clear - Kz;lia). destruct (parts_date _ _ _ _ K Pt) as (V & P64).
 pose proof (lin3xv1_margin.root_margin4 _ K) as Mg. assert (Cq:rootDate (level (S n0))<lastTurn (level (S n0))) by (clear - Mg;lia).
 assert (Big:2*(8*level (S n0)+64)<=rootDate (level (S n0))) by (clear - V A0;lia).
 destruct (one n0 (pS t) (pQ t)) eqn:O.
 - destruct (proj2 Os n0 z Kz Z1 P64 _ _ O) as (_ & Sk). exact (parts_good n0 z true t _ N Pt (Sk Cq Big) (fun _=>eq_refl)).
 - destruct (proj2 Ts n0 z Kz Z1 P64 _ _ St) as (_ & Sk). exact (parts_good n0 z false t _ N Pt (proj1 (Sk Cq)) ltac:(discriminate)).
Qed.
Definition prodAnyF (one two:stopTest) (n0 z:nat) (t:lin3xh0_reg.anyLevel) : bool :=
 match t with lin3xh0_reg.Reg r => prodF one two n0 z (lin3xs4_over.prodOf r) | lin3xh0_reg.Uni r => prodF one two n0 z (lin3xs4_over.prodOfU r) | _ => false end.
Theorem prodAnyF_eq one two n0 z t : oneSound one -> twoSound two -> prodAnyF one two n0 z t=prodAnyG one two n0 z t.
Proof. intros A B. destruct t as [r|r|r];cbn [prodAnyF prodAnyG];[apply (prodF_eq _ _ _ _ _ A B)|reflexivity|apply (prodF_eq _ _ _ _ _ A B)]. Qed.
End WidthS.
