From BusyCoq Require BB62 TM.
From L3 Require lin3ex1_branch lin3i22_rear lin3v05_end lin3w48_c_x40_level lin3w48_c_y01h_level lin3x32_frame lin3x43_level lin3x51_reg lin3x52_kid lin3x54_level lin3x56_kid lin3x59_level lin3x61_kid lin3y01h_cap lin3y03_kid.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3y03_num lin3y03_level lin3w48_fast.
Local Open Scope nat_scope.
Local Notation Wk := lin3v05_end.Wk.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation lineEntry := lin3x32_frame.lineEntry.
Definition foldThreeT (n0 z:nat) (r:RegLevel) : bool := modT (level (S n0)) 3 &&& match gS r,gR r,gW r with Three,First,Paid => true | _,_,_ => false end &&& commonT n0 z r.
Definition regAny (n0 z:nat) (r:RegLevel) : bool :=
 if regT n0 z r then true else if foldThreeT n0 z r then true else if lin3x54_level.regT1 n0 z r then true else if lin3x59_level.regT2 n0 z r then true else lin3ex1_branch.fullT n0 z r.
Definition kidAny (n0 z:nat) (r:RegLevel) : bool :=
 if lin3y03_kid.kidT n0 z (Z.to_nat (gC r mod 4)) r then true else if lin3x52_kid.voidT n0 z r then true else if lin3x56_kid.threeT n0 z r then true else
 if lin3x61_kid.twoT n0 z r then true else lin3ex1_branch.switchT n0 z r.
Inductive table := Reg (r:RegLevel) | Kid (r:RegLevel) | Line (r:lin3w48_c_y01h_level.LineLevel) | Occ (r:lin3w48_c_x40_level.OccLevel).
Definition tableOK (k:nat) (t:table) : bool := match k mod 4,t with
 | 0,Kid r => Nat.leb 9 k &&& kidAny (k-5) (k-7) r
 | 1,Line r => Nat.leb 9 k &&& lin3x43_level.lineX (k-4) r
 | 1,Occ r => Nat.leb 9 k &&& lin3w48_c_x40_level.levelT (k-4) r
 | 2,Reg r | 3,Reg r => Nat.leb 9 k &&& regAny (k-5) (k-7) r
 | _,_ => false end.
Local Notation stepTo src P := (exists dst,src -[tm]->+ dst /\ P dst).
Theorem reg_any n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> regAny n0 z r=true -> stepTo src (nextAt (S n0) (S z) false (Wk (S (S n0)) (S z))).
Proof.
 intros Start Nx H. unfold regAny in H.
 destruct (regT n0 z r) eqn:E1;[exact (reg_level n0 z r src Start Nx E1)|].
 destruct (foldThreeT n0 z r) eqn:E2.
 { unfold foldThreeT in E2. apply both in E2. destruct E2 as (E2 & T). apply both in E2. destruct E2 as (M & B). apply Nat.eqb_eq in M.
   destruct (gS r) eqn:A1,(gR r) eqn:A2,(gW r) eqn:A3;try discriminate B. exact (lin3x51_reg.fold_three_level n0 z r src Start Nx M A1 A2 A3 T). }
 destruct (lin3x54_level.regT1 n0 z r) eqn:E3;[exact (lin3x54_level.wide_one_level n0 z r src Start Nx E3)|].
 destruct (lin3x59_level.regT2 n0 z r) eqn:E4;[exact (lin3x59_level.two_low_level n0 z r src Start Nx E4)|].
 exact (lin3ex1_branch.full_level n0 z r src Start Nx H).
Qed.
Theorem kid_any n0 z r (src:Q*tape) : c0 -[tm]->+ src -> nextAt n0 z false (Wk (S n0) z) src -> kidAny n0 z r=true -> stepTo src (lineEntry (S n0) z).
Proof.
 intros Start Nx H. unfold kidAny in H.
 destruct (lin3y03_kid.kidT n0 z (Z.to_nat (gC r mod 4)) r) eqn:E1;[eapply lin3y03_kid.kid_line;eassumption|].
 destruct (lin3x52_kid.voidT n0 z r) eqn:E2;[eapply lin3x52_kid.void_line;eassumption|].
 destruct (lin3x56_kid.threeT n0 z r) eqn:E3;[eapply lin3x56_kid.three_occ_line;eassumption|].
 destruct (lin3x61_kid.twoT n0 z r) eqn:E4;[eapply lin3x61_kid.two_line;eassumption|].
 exact (lin3ex1_branch.switch_line n0 z r src Start Nx H).
Qed.
Definition entry (k:nat) (c:Q*tape) : Prop := nextAt (k-5) (k-7) false (Wk (k-4) (k-7)) c.
Definition regular (k:nat) (c:Q*tape) : Prop := c0 -[tm]->+ c /\ entry k c.
Lemma shift k : 9<=k -> exists j,k=9+j. Proof. intro H. exists (k-9). lia. Qed.
Theorem one_level k t c : k mod 4=2 \/ k mod 4=3 -> tableOK k t=true -> regular k c -> stepTo c (regular (S k)).
Proof.
 intros M T (Start & En). unfold tableOK in T.
 assert (H:exists r,Nat.leb 9 k &&& regAny (k-5) (k-7) r=true) by (destruct M as [M|M];rewrite M in T;destruct t;try discriminate T;eexists;exact T).
 clear T. destruct H as (r & T). apply both in T. destruct T as (K & T). apply Nat.leb_le in K. destruct (shift k K) as (j & ->).
 destruct (reg_any (4+j) (2+j) r c Start En T) as (dst & Run & Nx). exists dst. split;[exact Run|]. split;[exact (progress_trans _ _ _ _ Start Run)|exact Nx].
Qed.
Theorem child_exit k t c : k mod 4=0 -> tableOK k t=true -> regular k c -> stepTo c (lineEntry (k-4) (k-7)).
Proof.
 intros M T (Start & En). unfold tableOK in T. rewrite M in T. destruct t as [r|r|r|r];try discriminate T.
 apply both in T. destruct T as (K & T). apply Nat.leb_le in K. destruct (shift k K) as (j & ->). exact (kid_any (4+j) (2+j) r c Start En T).
Qed.
Theorem line_exit k t c d : k mod 4=1 -> tableOK k t=true -> c0 -[tm]->+ c -> c -[tm]->+ d -> lineEntry (k-5) (k-8) d -> stepTo c (regular (S k)).
Proof.
 intros M T Start Run En. unfold tableOK in T. rewrite M in T.
 assert (H:exists dst,c -[tm]->+ dst /\ nextAt (k-4) (k-6) false (Wk (S (k-4)) (k-6)) dst /\ 9<=k).
 { destruct t as [r|r|r|r];try discriminate T;apply both in T;destruct T as (K & T);apply Nat.leb_le in K;destruct (shift k K) as (j & ->).
   - destruct (lin3x43_level.level_X (5+j) r c d Start Run En T) as (dst & R & N). exact (ex_intro _ dst (conj R (conj N K))).
   - destruct (lin3w48_c_x40_level.occupied_level (5+j) r c d Start Run En T) as (dst & R & N). exact (ex_intro _ dst (conj R (conj N K))). }
 destruct H as (dst & R & N & K). exists dst. split;[exact R|]. split;[exact (progress_trans _ _ _ _ Start R)|]. destruct (shift k K) as (j & ->). exact N.
Qed.
Definition stepAt (k:nat) : Prop := match k mod 4 with
 | 0 => forall c,regular k c -> stepTo c (lineEntry (k-4) (k-7))
 | 1 => forall c d,c0 -[tm]->+ c -> c -[tm]->+ d -> lineEntry (k-5) (k-8) d -> stepTo c (regular (S k))
 | _ => forall c,regular k c -> stepTo c (regular (S k)) end.
Definition levelOK (k:nat) : Prop := exists t,tableOK k t=true.
Theorem table_step k : levelOK k -> stepAt k.
Proof.
 intros (t & T). unfold stepAt. destruct (k mod 4) as [|[|m]] eqn:M.
 - intros c R. exact (child_exit k t c M T R).
 - intros c d S R E. exact (line_exit k t c d M T S R E).
 - intros c R. apply (one_level k t c);[|exact T|exact R]. pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)) as B. rewrite M in B|-*. clear - B. lia.
Qed.
Lemma mod_next k : S k mod 4=match k mod 4 with 3 => 0 | m => S m end.
Proof.
 pose proof (Nat.div_mod_eq k 4) as E. pose proof (Nat.mod_upper_bound k 4 ltac:(discriminate)) as B.
 destruct (k mod 4) as [|[|[|[|m]]]];[| | | |clear - B;lia];symmetry;[apply (Nat.mod_unique _ _ (k/4))|apply (Nat.mod_unique _ _ (k/4))|apply (Nat.mod_unique _ _ (k/4))|apply (Nat.mod_unique _ _ (S (k/4)))];clear - E;lia.
Qed.
Lemma past k c : 9<=k -> k mod 4<>1 -> stepAt k -> stepAt (S k) -> regular k c -> exists k' c',(k'=S k \/ k'=S (S k)) /\ k' mod 4<>1 /\ c -[tm]->+ c' /\ regular k' c'.
Proof.
 intros K9 N S1 S2 R. pose proof (mod_next k) as M1. pose proof (mod_next (S k)) as M2. unfold stepAt in S1,S2.
 destruct (k mod 4) as [|[|m]] eqn:M;[|contradiction|].
 - rewrite M1 in S2,M2. destruct (S1 c R) as (d & Run & En). destruct (shift k K9) as (j & E). subst k.
   destruct (S2 c d (proj1 R) Run En) as (e & Run2 & R2). exists (S (S (9+j))),e. split;[right;reflexivity|]. split;[rewrite M2;discriminate|]. exact (conj Run2 R2).
 - destruct (S1 c R) as (d & Run & R1). exists (S k),d. split;[left;reflexivity|]. split;[rewrite M1;destruct m as [|[|m]];discriminate|]. exact (conj Run R1).
Qed.
Theorem levels_run k0 K c : 9<=k0 -> k0 mod 4<>1 -> K mod 4<>1 -> k0<=K -> (forall k,k0<=k<K -> levelOK k \/ stepAt k) -> regular k0 c -> exists d,c -[tm]->* d /\ regular K d.
Proof.
 intros K9 M0 MK L H R.
 assert (G:forall f k c,K-k<=f -> 9<=k -> k0<=k<=K -> k mod 4<>1 -> regular k c -> exists d,c -[tm]->* d /\ regular K d).
 { induction f as [|f IH];intros k a F K1 B M Ra.
   - assert (k=K) by (clear - F B;lia). subst k. exists a. split;[constructor|exact Ra].
   - destruct (Nat.eq_dec k K) as [->|Ne];[exists a;split;[constructor|exact Ra]|].
     assert (St:forall i,k0<=i<K -> stepAt i) by (intros i I;destruct (H i I) as [O|O];[exact (table_step i O)|exact O]).
     destruct (Nat.eq_dec (S k) K) as [E|Ne2].
     + assert (Mk:k mod 4<>0) by (intro Z;pose proof (mod_next k) as X;rewrite Z,E in X;contradiction).
       pose proof (St k ltac:(clear - B Ne;lia)) as S1. unfold stepAt in S1. destruct (k mod 4) as [|[|m]];[contradiction|contradiction|].
       destruct (S1 a Ra) as (d & Run & Rd). rewrite E in Rd. exists d. split;[apply progress_evstep;exact Run|exact Rd].
     + destruct (past k a K1 M (St k ltac:(clear - B Ne;lia)) (St (S k) ltac:(clear - B Ne Ne2;lia)) Ra) as (k' & b & D & M' & Run & Rb).
       destruct (IH k' b ltac:(clear - F D B Ne;lia) ltac:(clear - K1 D;lia) ltac:(clear - B D Ne Ne2;lia) M' Rb) as (d & Run2 & Rd).
       exists d. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Run) Run2)|exact Rd]. }
 exact (G (K-k0) k0 c (le_n _) K9 (conj (le_n _) L) M0 R).
Qed.
Theorem never_halts k0 c : 9<=k0 -> k0 mod 4<>1 -> regular k0 c -> (forall k,k0<=k -> levelOK k \/ stepAt k) -> ~halts tm c0.
Proof.
 intros K9 M0 R H. assert (St:forall k,k0<=k -> stepAt k) by (intros i I;destruct (H i I) as [O|O];[exact (table_step i O)|exact O]).
 assert (N:~halts tm c).
 { apply (progress_nonhalt tm (fun a=>exists k,k0<=k /\ k mod 4<>1 /\ regular k a) c);[|exists k0;exact (conj (le_n _) (conj M0 R))].
   intros a (k & L & M & Ra). destruct (past k a (Nat.le_trans _ _ _ K9 L) M (St k L) (St (S k) (Nat.le_trans _ _ _ L (Nat.le_succ_diag_r k))) Ra) as (k' & b & D & M' & Run & Rb).
   exists b. split;[|exact Run]. exists k'. split;[clear - D L;lia|exact (conj M' Rb)]. }
 intro Hl. apply N. destruct R as (Start & _). exact (proj1 (halts_evstep_iff _ _ _ (progress_evstep _ _ _ Start)) Hl).
Qed.
Corollary never_halts_gen (gen:nat->table) k0 c : 9<=k0 -> k0 mod 4<>1 -> regular k0 c -> (forall k,k0<=k -> tableOK k (gen k)=true) -> ~halts tm c0.
Proof. intros K9 M R H. apply (never_halts k0 c K9 M R). intros k L. left. exists (gen k). exact (H k L). Qed.
Theorem cap_line k : k mod 4=1 -> levelOK k -> k<=166.
Proof.
 intros M (t & T). unfold tableOK in T. rewrite M in T. destruct t as [r|r|r|r];try discriminate T;apply both in T;destruct T as (K & T);apply Nat.leb_le in K.
 - assert (C:lin3w48_c_y01h_level.classT (k-4) r=true).
   { unfold lin3x43_level.lineX,lin3x43_level.liftLine,lin3x43_level.liftBase,lin3w48_c_y01h_level.lineT,lin3w48_c_y01h_level.baseT in T.
     destruct (lin3x43_level.stepL r);repeat rewrite lin3y01h_cap.lazy_and in T;tauto. }
   unfold lin3w48_c_y01h_level.classT in C. repeat rewrite lin3y01h_cap.lazy_and in C. destruct C as (((_ & C) & _) & _).
   apply Nat.leb_le in C. unfold level in C. clear - C K. lia.
 - assert (C:lin3w48_c_x40_level.classO (k-4) r=true) by (unfold lin3w48_c_x40_level.levelT in T;repeat rewrite lin3y01h_cap.lazy_and in T;tauto).
   unfold lin3w48_c_x40_level.classO in C. repeat rewrite lin3y01h_cap.lazy_and in C. destruct C as (((_ & C) & _) & _).
   apply Nat.leb_le in C. unfold level in C. clear - C K. lia.
Qed.
Theorem cap_vacuous k0 : ~(forall k,k0<=k -> levelOK k).
Proof.
 intro H. pose proof (cap_line (169+4*k0)) as C.
 assert (M:(169+4*k0) mod 4=1) by (symmetry;apply (Nat.mod_unique _ _ (42+k0));clear;lia).
 pose proof (C M (H (169+4*k0) ltac:(clear;lia))) as D. clear - D. lia.
Qed.
