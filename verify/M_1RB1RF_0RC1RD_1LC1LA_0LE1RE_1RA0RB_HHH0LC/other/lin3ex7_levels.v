From BusyCoq Require BB62 TM.
From L3 Require lin3ex7_c_ex1_branch lin3ex7_c_x51_reg lin3ex7_c_x52_kid lin3ex7_c_x54_level lin3ex7_c_x56_kid lin3ex7_c_x59_level lin3ex7_c_x61_kid lin3ex7_c_y03_kid lin3ex7_c_y03_level lin3ex7_pow lin3i22_rear lin3v05_end lin3w48_c_x40_level lin3x32_frame lin3x43_level lin3y03_num.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3w48_fast lin3y03_level lin3ex1_levels.
Local Open Scope nat_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation lineEntry := lin3x32_frame.lineEntry.
Local Notation stepTo src P := (exists dst,src -[tm]->+ dst /\ P dst).
Notation both := lin3y03_num.both.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Definition foldThreeW (n0 z:nat) (r:RegLevel) : bool := lin3ex7_c_y03_level.modT (level (S n0)) 3 &&& match gS r,gR r,gW r with lin3y03_num.Three,lin3y03_num.First,Paid => true | _,_,_ => false end &&& lin3ex7_c_y03_level.commonT n0 z r.
Definition regAnyW (n0 z:nat) (r:RegLevel) : bool :=
 if lin3ex7_c_y03_level.regT n0 z r then true else if foldThreeW n0 z r then true else if lin3ex7_c_x54_level.regT1 n0 z r then true else if lin3ex7_c_x59_level.regT2 n0 z r then true else lin3ex7_c_ex1_branch.fullT n0 z r.
Definition kidAnyW (n0 z:nat) (r:RegLevel) : bool :=
 if lin3ex7_c_y03_kid.kidT n0 z (Z.to_nat (gC r mod 4)) r then true else if lin3ex7_c_x52_kid.voidT n0 z r then true else if lin3ex7_c_x56_kid.threeT n0 z r then true else
 if lin3ex7_c_x61_kid.twoT n0 z r then true else lin3ex7_c_ex1_branch.switchT n0 z r.
Definition tableW (k:nat) (t:table) : bool := match k mod 4,t with
 | 0,Kid r => Nat.leb 9 k &&& kidAnyW (k-5) (k-7) r
 | 1,Line r => Nat.leb 9 k &&& lin3x43_level.lineX (k-4) r
 | 1,Occ r => Nat.leb 9 k &&& lin3w48_c_x40_level.levelT (k-4) r
 | 2,Reg r | 3,Reg r => Nat.leb 9 k &&& regAnyW (k-5) (k-7) r
 | _,_ => false end.
Theorem reg_anyW n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> regAnyW n0 z r=true -> stepTo src (nextAt (S n0) (S z) false (Wk (S (S n0)) (S z))).
Proof.
 intros Start Nx H. unfold regAnyW in H.
 destruct (lin3ex7_c_y03_level.regT n0 z r) eqn:E1;[exact (lin3ex7_c_y03_level.reg_level n0 z r src Start Nx E1)|].
 destruct (foldThreeW n0 z r) eqn:E2.
 { unfold foldThreeW in E2. apply both in E2. destruct E2 as (E2 & T). apply both in E2. destruct E2 as (M & B). apply Nat.eqb_eq in M.
   destruct (gS r) eqn:A1,(gR r) eqn:A2,(gW r) eqn:A3;try discriminate B. exact (lin3ex7_c_x51_reg.fold_three_level n0 z r src Start Nx M A1 A2 A3 T). }
 destruct (lin3ex7_c_x54_level.regT1 n0 z r) eqn:E3;[exact (lin3ex7_c_x54_level.wide_one_level n0 z r src Start Nx E3)|].
 destruct (lin3ex7_c_x59_level.regT2 n0 z r) eqn:E4;[exact (lin3ex7_c_x59_level.two_low_level n0 z r src Start Nx E4)|].
 exact (lin3ex7_c_ex1_branch.full_level n0 z r src Start Nx H).
Qed.
Theorem kid_anyW n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> kidAnyW n0 z r=true -> stepTo src (lineEntry (S n0) z).
Proof.
 intros Start Nx H. unfold kidAnyW in H.
 destruct (lin3ex7_c_y03_kid.kidT n0 z (Z.to_nat (gC r mod 4)) r) eqn:E1;[eapply lin3ex7_c_y03_kid.kid_line;eassumption|].
 destruct (lin3ex7_c_x52_kid.voidT n0 z r) eqn:E2;[eapply lin3ex7_c_x52_kid.void_line;eassumption|].
 destruct (lin3ex7_c_x56_kid.threeT n0 z r) eqn:E3;[eapply lin3ex7_c_x56_kid.three_occ_line;eassumption|].
 destruct (lin3ex7_c_x61_kid.twoT n0 z r) eqn:E4;[eapply lin3ex7_c_x61_kid.two_line;eassumption|].
 exact (lin3ex7_c_ex1_branch.switch_line n0 z r src Start Nx H).
Qed.
Lemma line_same k t : k mod 4=1 -> tableW k t=tableOK k t.
Proof. intro M. unfold tableW,tableOK. rewrite M. destruct t;reflexivity. Qed.
Theorem step_ofW k t : tableW k t=true -> stepAt k.
Proof.
 intro T. destruct (Nat.eq_dec (k mod 4) 1) as [M|M1].
 { apply table_step. exists t. rewrite <-(line_same k t M). exact T. }
 pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)) as B. unfold stepAt. unfold tableW in T.
 destruct (k mod 4) as [|[|m]] eqn:M;[|contradiction|].
 - destruct t as [r|r|r|r];try discriminate T. apply both in T. destruct T as (K & T). apply Nat.leb_le in K. destruct (shift k K) as (j & ->).
   intros c (Start & En). exact (kid_anyW (4+j) (2+j) r c Start En T).
 - assert (H:exists r,Nat.leb 9 k &&& regAnyW (k-5) (k-7) r=true) by (destruct m as [|[|m]];[| |exfalso;clear - B;lia];destruct t;try discriminate T;eexists;exact T).
   clear T. destruct H as (r & T). apply both in T. destruct T as (K & T). apply Nat.leb_le in K. destruct (shift k K) as (j & ->).
   intros c (Start & En). destruct (reg_anyW (4+j) (2+j) r c Start En T) as (dst & Run & Nx). exists dst. split;[exact Run|]. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
End WidthS.
Definition levelOKw (k:nat) : Prop := exists (w:lin3ex7_pow.Width) t,tableW (wdt:=w) k t=true.
Theorem tableW_step k : levelOKw k -> stepAt k.
Proof. intros (w & t & T). exact (step_ofW k t T). Qed.
Theorem levels_runW k0 K c : 9<=k0 -> k0 mod 4<>1 -> K mod 4<>1 -> k0<=K -> (forall k,k0<=k<K -> levelOKw k \/ stepAt k) -> regular k0 c -> exists d,c -[tm]->* d /\ regular K d.
Proof.
 intros K9 M0 MK L H R. apply (levels_run k0 K c K9 M0 MK L);[|exact R]. intros k B. right. destruct (H k B) as [O|O];[exact (tableW_step k O)|exact O].
Qed.
Theorem never_haltsW k0 c : 9<=k0 -> k0 mod 4<>1 -> regular k0 c ->
 (forall k,k0<=k -> k mod 4<>1 -> levelOKw k \/ stepAt k) -> (forall k,k0<=k -> k mod 4=1 -> levelOKw k \/ stepAt k) -> ~halts tm c0.
Proof.
 intros K9 M0 R H1 H2. apply (never_halts k0 c K9 M0 R). intros k L. right.
 destruct (Nat.eq_dec (k mod 4) 1) as [M|M];[destruct (H2 k L M) as [O|O]|destruct (H1 k L M) as [O|O]];first [exact (tableW_step k O)|exact O].
Qed.
