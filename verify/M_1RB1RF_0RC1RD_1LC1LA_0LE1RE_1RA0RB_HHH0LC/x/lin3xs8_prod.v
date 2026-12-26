From BusyCoq Require BB62 TM.
From L3 Require lin3ex4_pass lin3i22_rear lin3i48_level lin3r_rules lin3v05_end lin3w48_fast lin3xe2_num lin3xh0_reg lin3xm8_reg lin3xs4_reg lin3xs8_test lin3xf5_kid lin3xs4_parts lin3xs4_product lin3xs4_rows.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast.
From L3 Require Import lin3xe2_num.
Local Open Scope nat_scope.
From L3 Require Import lin3xe2_reg lin3xh0_reg lin3xs4_reg lin3xs8_test.
(* lin3xs8_prod: THE THINNEST CHECKER using the full-merge stop part (lin3xs8_test.full_gone_stop) for an ISOLATED level test: the product checker of lin3xs4_reg with its stop
   test replaced by the part's own test (route, fullT, overT); roots, second row and rows are lin3xs4's parts unchanged.  In the product form this is one more STOP instance, nothing else.
   Not a statement that the machine never halts. *)
Definition fullStop (n0:nat) (Q:Z) : bool := let k:=level (S n0) in ((if m2 k then true else m3 k) &&& fullT k Q) &&& lin3xf5_kid.overT k Q.
Definition prodFullT (n0 z:nat) (t:ProdLevel) : bool := numT (level (S n0)) z t &&& (fullStop n0 (pQ t) &&& partsT n0 z true t).
Local Notation StopOK := lin3xs4_stop.StopOK.
Local Notation lastTurn := lin3e699_guard.lastTurn.
Local Notation rootDate := lin3e671_law.rootDate.
Theorem prod_full_step n0 z t (src:Q*tape) : c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z) src -> prodFullT n0 z t=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold prodFullT,fullStop,numT,partsT,zeroPart,headT in H. cbv zeta in H. set (k:=level (S n0)) in *.
 apply both in H. destruct H as (H & Pt). apply both in Pt. destruct Pt as (St & Pt). do 4 (apply both in H;let A:=fresh "A" in destruct H as (H & A)).
 apply Nat.eqb_eq in H. rename H into Kz. apply Nat.leb_le in A2. apply Z.leb_le in A,A0,A1. rename A2 into Z1.
 assert (K:7<=k) by (clear - Kz;lia).
 assert (Dt:exists r,rootT k r (pC t)=true \/ lin3xh1_reg.rootW k (pC t)=true).
 { destruct (snd (pTwo t)) eqn:Kd;
   try (apply both in Pt;destruct Pt as (Pt & _);destruct (plainR (pR t));[apply both in Pt;destruct Pt as (Pt & _);exists (pR t);left;exact Pt|];
     unfold occT,occOne,occThree in Pt;destruct (pC t mod 4=?1)%Z;[apply both in Pt;destruct Pt as (_ & Pt);destruct (rootT k (pR t) (pC t)) eqn:Rt;[exists (pR t);left;exact Rt|apply both in Pt;destruct Pt as (_ & Pt);exists High;right;exact Pt]
      |do 2 (apply both in Pt;destruct Pt as (Pt & _));apply both in Pt;destruct Pt as (_ & Pt);exists (pR t);left;exact Pt]).
   apply both in Pt. destruct Pt as (Pt & _). apply both in Pt. destruct Pt as (_ & Pt). exists (pR t). left. exact Pt. }
 assert (VP:Z.of_nat (rootDate k)=pC t /\ (64<=lin3e83_law.pK k)%Z).
 { destruct Dt as (r & [D|D]);[destruct (root_ok k r _ K D) as (V & P & _)|destruct (lin3xh1_reg.rootW_ok k _ K D) as (V & P & _)];exact (conj V P). }
 clear Dt. destruct VP as (V & P64). assert (Big:2*(8*k+64)<=rootDate k) by (clear - V A0;lia).
 pose proof (scale_ok k) as EX. pose proof (final_ok k (pC t) ltac:(clear - A0;lia) V) as EF.
 (* the stop: the full-merge part, marker 0 gone *)
 apply both in St. destruct St as (St & Ov). apply both in St. destruct St as (Rq & F).
 assert (Sp:exists mm,StopOK (S n0) z mm /\ lin3xs4_parts.Vis n0 mm /\ (true=true -> mm=S (lastTurn k))).
 { destruct (full_ok k _ K F) as (VQ & _).
   exists (S (lastTurn k)). split;[|split;[left;reflexivity|reflexivity]].
   exact (full_gone_stop n0 z (pQ t) Kz Z1 P64 (route_ok n0 Rq) F Ov ltac:(fold k in VQ;fold k;clear - V VQ A;lia) Big). }
 destruct Sp as (mm & Sk & Vi & Vo).
 pose proof (cap_ok z A1) as Zb.
 destruct (snd (pTwo t)) eqn:Kd.
 5:{ apply both in Pt. destruct Pt as (Pt & Rw). apply both in Pt. destruct Pt as (Pl & Ro).
   destruct (plain_root n0 z Kz P64 Big _ _ Pl Ro) as (R & _ & Lb & Rk).
   unfold zeroT2 in Rw. cbv zeta in Rw. do 3 (apply both in Rw;let A:=fresh "R" in destruct Rw as (Rw & A)). apply front_ok in Rw. rewrite rest_eq in R0.
   destruct (lin3xi2_num.zero_facts k _ _ _ K EX EF R2) as (E2 & Zt & _ & Ch).
   pose proof (proj2 (lin3e786_test.second_train k K) Ch) as Tp.
   exact (lin3xs4_product.product_level n0 z mm R _ Kz Sk (Rk mm Vi) (lin3xs4_tails.zero_entry n0 z Kz R _ _ _ _ _ EX E2 Zt Tp R0 Z1 Zb Lb)
     (lin3xs4_tails.zero_rows n0 z Kz (lin3xs4_product.rF R) _ _ _ _ _ EX E2 Zt R0 Z1 R1 Rw) src Start Nx). }
 all:apply both in Pt;destruct Pt as (Pt & Tl);destruct (plainR (pR t)) eqn:Pl;
  [apply both in Pt;destruct Pt as (Ro & Se);destruct (plain_root n0 z Kz P64 Big _ _ Pl Ro) as (R & La & _ & Rk);
   destruct (sec_ok n0 z Kz Z1 _ _ _ EF Se) as (E2 & w2 & S2 & So);destruct (tail_ok n0 z Kz A1 _ _ _ E2 Tl) as (T1 & T2);
   exact (lin3xs4_parts.parts_level n0 z Kz Z1 Zb mm R _ w2 _ _ Sk (Rk mm) La S2 (So _) T1 T2 src Start Nx)|].
 all:unfold occT,occOne,occThree in Pt;destruct (pC t mod 4=?1)%Z eqn:M1;
  [pose proof (mod_nat k (pC t) 1 V M1) as M;apply both in Pt;destruct Pt as (Se & Ro);destruct (sec_ok n0 z Kz Z1 _ _ _ EF Se) as (E2 & w2 & S2 & So);destruct (tail_ok n0 z Kz A1 _ _ _ E2 Tl) as (T1 & T2);
   pose proof (lin3xs4_rows.second_law_one n0 w2 (c12 n0 Big) ltac:(fold k;rewrite M;discriminate) S2) as S3;
   destruct (rootT k (pR t) (pC t)) eqn:Rt;
   [destruct (occ_one_root n0 z Kz Z1 P64 Big _ _ Ro Rt M) as (R & La & Ef & Rk);
    exact (lin3xs4_parts.parts_level n0 z Kz Z1 Zb mm R _ w2 _ _ Sk (Rk mm) La S3 (So _) T1 T2 src Start Nx)
   |apply both in Ro;destruct Ro as (Ro & Rw);rewrite (Vo eq_refl) in Sk;
    destruct (occ_wide_root n0 z Kz Z1 P64 Big _ Rw M) as (R & La & Ef & Rk);
    exact (lin3xs4_parts.parts_level n0 z Kz Z1 Zb _ R _ w2 _ _ Sk (fun _=>Rk) La S3 (So _) T1 T2 src Start Nx)]|].
 all:do 5 (apply both in Pt;let A:=fresh "B" in destruct Pt as (Pt & A));try discriminate B3.
 pose proof (mod_nat k (pC t) 3 V Pt) as M.
 destruct (sec_three n0 z Kz Z1 Big _ _ EF M B0 B) as (E2 & Tw & S2 & So). destruct (tail_ok n0 z Kz A1 _ _ _ E2 Tl) as (T1 & T2).
 destruct (occ_three_root n0 z Kz Z1 P64 Big _ _ B2 B1 M Tw) as (R & La & Ef & Rk).
 rewrite <-Ef in So.
 exact (lin3xs4_parts.parts_level n0 z Kz Z1 Zb mm R _ _ _ _ Sk (Rk mm) La S2 So T1 T2 src Start Nx).
Qed.
