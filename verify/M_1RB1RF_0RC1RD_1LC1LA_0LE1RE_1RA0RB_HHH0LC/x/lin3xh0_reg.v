From BusyCoq Require BB62 TM.
From L3 Require lin3xd8_reg lin3ex4_wide lin3xd7_reg lin3x92_level lin3ex4_pass lin3xe2_num lin3xe2_reg lin3xe6_reg lin3xe9_reg lin3xe9_kid lin3xf5_kid lin3xf5_reg lin3xe4_kid lin3xe3_line lin3xd9_reg lin3xe0_reg lin3xf1_reg lin3xg0_reg lin3xh1_reg lin3xi9_reg lin3y04_level lin3y04_kid lin3i22_rear lin3v05_end lin3x32_frame.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3e221_loop lin3w48_fast lin3y03_num lin3y03_level.
Local Open Scope nat_scope.
(* lin3xh0_reg: ONE checker for every regular and child level with a rechecked branch.  n0 = level - 5, z = level - 7 (the premise is nextAt n0 z); every branch forms the level value itself.
   The branches use three record types, so the table is a SUM:
     Reg r  : lin3y03_level.RegLevel (lin3xd8's allR; wideLowT, overAll with goneT / zeroR / goneAll inside, prodM, prodL, pass2T, swT, shT, highT; child: goneAll, kidM)
     Old r  : lin3y04_level.RegLevel (stop Switch, row kind Tie4, fold Wide / Void; tests of the old 192-bit side)
     Uni r  : lin3xe2_reg.UniLevel   (one kind per row: an odd unpaid row at any index)
   Only a case split into the branches' own theorems; no new mathematics and no level cap of its own.  The branches with cheap head tests stand first. *)
Inductive anyLevel := Reg (r:lin3y03_level.RegLevel) | Old (r:lin3y04_level.RegLevel) | Uni (r:lin3xe2_reg.UniLevel).
Definition newR (n0 z:nat) (r:lin3y03_level.RegLevel) : bool :=
 if lin3xe6_reg.wideLowT n0 z r then true else if lin3xd9_reg.prodM n0 z r then true else if lin3xe0_reg.prodL n0 z r then true
 else if lin3xf1_reg.pass2T n0 z r then true else if lin3xg0_reg.swT n0 z r then true else if lin3xi9_reg.shT n0 z r then true else if lin3xh1_reg.highT n0 z r then true else if lin3xf5_reg.overAll n0 z r then true else lin3xe9_reg.zeroR n0 z r.
Definition newK (n0 z:nat) (r:lin3y03_level.RegLevel) : bool := if lin3xe4_kid.kidM n0 z r then true else lin3xf5_reg.overAll n0 z r.
Definition oldKid (n0 z:nat) (r:lin3y04_level.RegLevel) : bool := lin3y04_kid.kidT n0 z (Z.to_nat (lin3y04_level.gC r mod 4)) r.
Definition allR2 (n0 z:nat) (t:anyLevel) : bool :=
 if Nat.eqb (level (S n0) mod 4) 0
 then match t with Reg r => if newK n0 z r then true else lin3xd8_reg.allR n0 z r | Old r => oldKid n0 z r | Uni _ => false end
 else match t with Reg r => if newR n0 z r then true else lin3xd8_reg.allR n0 z r | Old r => lin3y04_level.regT n0 z r | Uni r => lin3xe2_reg.uniLevelT n0 z r end.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Theorem all_levelR2 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> allR2 n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H M. unfold allR2 in H. pose proof (proj2 (Nat.eqb_neq _ _) M) as E0. rewrite E0 in H. destruct t as [r|r|r].
 - destruct (newR n0 z r) eqn:N;[|exact (lin3xd8_reg.all_levelR n0 z r src Start Nx H M)]. clear H. unfold newR in N.
   destruct (lin3xe6_reg.wideLowT n0 z r) eqn:E1;[exact (lin3xe6_reg.wide_low_level n0 z r src Start Nx E1)|].
   destruct (lin3xd9_reg.prodM n0 z r) eqn:E2;[exact (lin3xd9_reg.merged_level n0 z r src Start Nx E2)|].
   destruct (lin3xe0_reg.prodL n0 z r) eqn:E3;[exact (lin3xe0_reg.late_level n0 z r src Start Nx E3)|].
   destruct (lin3xf1_reg.pass2T n0 z r) eqn:E4;[exact (lin3xf1_reg.pass2_level n0 z r src Start Nx E4)|].
   destruct (lin3xg0_reg.swT n0 z r) eqn:E6;[exact (lin3xg0_reg.sw_level n0 z r src Start Nx E6)|].
   destruct (lin3xi9_reg.shT n0 z r) eqn:E8;[exact (lin3xi9_reg.short_level n0 z r src Start Nx E8)|].
   destruct (lin3xh1_reg.highT n0 z r) eqn:E7;[exact (lin3xh1_reg.high_level n0 z r src Start Nx E7)|].
   destruct (lin3xf5_reg.overAll n0 z r) eqn:E5;[|exact (lin3xe9_reg.zero_level n0 z r src Start Nx N)].
   destruct (lin3xf5_reg.over_level n0 z r src Start Nx E5) as (dst & Run & X). unfold lin3xe9_kid.exitOf in X. rewrite E0 in X. exact (ex_intro _ dst (conj Run X)).
 - exact (lin3y04_level.reg_level n0 z r src Start Nx H).
 - exact (lin3xe2_reg.uni_level n0 z r src Start Nx H).
Qed.
Theorem all_lineR2 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> allR2 n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx H M. unfold allR2 in H. pose proof (proj2 (Nat.eqb_eq _ _) M) as E0. rewrite E0 in H. destruct t as [r|r|r].
 - destruct (newK n0 z r) eqn:N;[|exact (lin3xd8_reg.all_lineR n0 z r src Start Nx H M)]. clear H. unfold newK in N.
   destruct (lin3xe4_kid.kidM n0 z r) eqn:E1;[exact (lin3xe3_line.lean2_line n0 z r src Start Nx E1)|].
   destruct (lin3xf5_reg.over_level n0 z r src Start Nx N) as (dst & Run & X). unfold lin3xe9_kid.exitOf in X. rewrite E0 in X. exact (ex_intro _ dst (conj Run X)).
 - exact (lin3y04_kid.kid_line n0 z _ r src Start Nx H).
 - discriminate H.
Qed.
(* KEEP: whatever a branch checker accepted is accepted *)
Lemma no0 k a : Nat.eqb (k mod 4) (S a)=true -> Nat.eqb (k mod 4) 0=false.
Proof. intro H. apply Nat.eqb_eq in H. rewrite H. reflexivity. Qed.
Lemma keep_new n0 z r : Nat.eqb (level (S n0) mod 4) 0=false -> newR n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof. intros E H. unfold allR2. rewrite E,H. reflexivity. Qed.
Lemma keep_newK n0 z r : Nat.eqb (level (S n0) mod 4) 0=true -> newK n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof. intros E H. unfold allR2. rewrite E,H. reflexivity. Qed.
Ltac into H := unfold newR,newK;repeat (first [rewrite H;reflexivity|match goal with |- (if ?b then true else _)=true => destruct b;[reflexivity|] end|exact H]).
Theorem keep_allR n0 z r : lin3xd8_reg.allR n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof. intro H. unfold allR2. rewrite H. destruct (Nat.eqb _ 0);[destruct (newK n0 z r)|destruct (newR n0 z r)];reflexivity. Qed.
Theorem keep_allW n0 z r : lin3ex4_wide.allW n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof. intro H. exact (keep_allR n0 z r (lin3xd8_reg.all_keepR n0 z r H)). Qed.
Theorem keep_wideLow n0 z r : lin3xe6_reg.wideLowT n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof.
 intro H. apply keep_new;[|unfold newR;rewrite H;reflexivity]. unfold lin3xe6_reg.wideLowT in H. cbv zeta in H. do 6 (apply both in H;destruct H as (H & _)). exact (no0 _ 1 H).
Qed.
Theorem keep_prodM n0 z r : lin3xd9_reg.prodM n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof.
 intro H. apply keep_new;[|into H]. unfold lin3xd9_reg.prodM in H. cbv zeta in H. do 3 (apply both in H;destruct H as (H & _)). exact (no0 _ 2 H).
Qed.
Theorem keep_prodL n0 z r : lin3xe0_reg.prodL n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof.
 intro H. apply keep_new;[|into H]. unfold lin3xe0_reg.prodL in H. cbv zeta in H. do 3 (apply both in H;destruct H as (H & _)). exact (no0 _ 2 H).
Qed.
Lemma route_no0 k : lin3xe9_reg.routeZ k=true -> Nat.eqb (k mod 4) 0=false.
Proof. unfold lin3xe9_reg.routeZ. destruct (Nat.eqb (k mod 4) 2) eqn:E;intro H;[exact (no0 _ 1 E)|exact (no0 _ 2 H)]. Qed.
Theorem keep_pass2 n0 z r : lin3xf1_reg.pass2T n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof.
 intro H. apply keep_new;[|into H]. unfold lin3xf1_reg.pass2T in H. cbv zeta in H. do 3 (apply both in H;destruct H as (H & _)). exact (route_no0 _ H).
Qed.
Theorem keep_sw n0 z r : lin3xg0_reg.swT n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof.
 intro H. apply keep_new;[|into H]. unfold lin3xg0_reg.swT in H. cbv zeta in H. do 5 (apply both in H;destruct H as (H & _)). exact (no0 _ 1 H).
Qed.
Theorem keep_over n0 z r : lin3xf5_reg.overAll n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof.
 intro H. destruct (Nat.eqb (level (S n0) mod 4) 0) eqn:E;[apply keep_newK;[exact E|]|apply keep_new;[exact E|]];into H.
Qed.
Theorem keep_gone n0 z r : lin3xe9_kid.goneT n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof. intro H. exact (keep_over n0 z r (lin3xf5_reg.over_keep_all n0 z r H)). Qed.
Theorem keep_zeroR n0 z r : lin3xe9_reg.zeroR n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof.
 intro H. apply keep_new;[|into H]. unfold lin3xe9_reg.zeroR in H. cbv zeta in H. do 5 (apply both in H;destruct H as (H & _)). exact (route_no0 _ H).
Qed.
Theorem keep_goneAll n0 z r : lin3xf5_kid.goneAll n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof.
 intro H. destruct (Nat.eqb (level (S n0) mod 4) 0) eqn:E.
 - apply keep_over. unfold lin3xf5_reg.overAll. rewrite E. exact H.
 - unfold lin3xf5_kid.goneAll in H. rewrite E in H. exact (keep_zeroR n0 z r H).
Qed.
Theorem keep_kidM n0 z r : lin3xe4_kid.kidM n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof.
 intro H. apply keep_newK;[|unfold newK;rewrite H;reflexivity]. unfold lin3xe4_kid.kidM in H. cbv zeta in H. do 5 (apply both in H;destruct H as (H & _)). apply both in H. exact (proj2 H).
Qed.
Theorem keep_old n0 z r : lin3y04_level.regT n0 z r=true -> allR2 n0 z (Old r)=true.
Proof.
 intro H. unfold allR2. replace (Nat.eqb (level (S n0) mod 4) 0) with false;[exact H|]. symmetry. unfold lin3y04_level.regT in H. cbv zeta in H. do 2 (apply both in H;destruct H as (H & _)).
 unfold lin3y04_level.routeT,lin3y04_level.modT in H. destruct (Nat.eqb _ 2) eqn:E in H;[exact (no0 _ 1 E)|]. destruct (Nat.eqb _ 3) eqn:E3 in H;[exact (no0 _ 2 E3)|discriminate H].
Qed.
Theorem keep_oldKid n0 z c r : lin3y04_kid.kidT n0 z c r=true -> allR2 n0 z (Old r)=true.
Proof.
 intro H. pose proof H as T. unfold lin3y04_kid.kidT in T. cbv zeta in T. destruct (lin3y04_kid.needOf c r) as [d|];[|discriminate T]. do 5 (apply both in T;destruct T as (T & _)). apply both in T. destruct T as (M & C).
 unfold allR2. rewrite M. unfold oldKid. apply Z.eqb_eq in C. rewrite C,Nat2Z.id. exact H.
Qed.
Lemma stop_no0 k s : lin3ex4_pass.stopR k s=true -> Nat.eqb (k mod 4) 0=false.
Proof.
 intro H. destruct (Nat.eqb (k mod 4) 0) eqn:E;[exfalso|reflexivity]. unfold lin3ex4_pass.stopR,modT in H. apply Nat.eqb_eq in E. rewrite E in H. destruct s;discriminate H.
Qed.
Theorem keep_uni n0 z r : lin3xe2_reg.uniLevelT n0 z r=true -> allR2 n0 z (Uni r)=true.
Proof.
 intro H. unfold allR2. replace (Nat.eqb (level (S n0) mod 4) 0) with false;[exact H|]. symmetry. unfold lin3xe2_reg.uniLevelT in H. cbv zeta in H. do 5 (apply both in H;destruct H as (H & _)).
 unfold lin3xe2_reg.uniStopR in H. destruct (lin3xe2_reg.uS r);solve [exact (stop_no0 _ _ H)|exact (no0 _ 2 H)].
Qed.
(* the branches inside allR that lin3xd8 stated no keep theorem for *)
Theorem keep_low n0 z r : lin3xd7_reg.lowLevelT n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof.
 intro H. apply keep_allR. unfold lin3xd8_reg.allR. rewrite H. replace (Nat.eqb (level (S n0) mod 4) 0) with false;[reflexivity|]. symmetry.
 unfold lin3xd7_reg.lowLevelT in H. cbv zeta in H. repeat (first [exact (stop_no0 _ _ H)|apply both in H;destruct H as (H & _)]).
Qed.
Theorem keep_regT5 n0 z r : lin3x92_level.regT5 n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof.
 intro H. apply keep_allR. unfold lin3xd8_reg.allR. rewrite H. replace (Nat.eqb (level (S n0) mod 4) 0) with false;[destruct (lin3xd7_reg.lowLevelT n0 z r);reflexivity|]. symmetry.
 unfold lin3x92_level.regT5 in H. cbv zeta in H. repeat (first [exact (no0 _ 2 H)|apply both in H;destruct H as (H & _)]).
Qed.
Theorem keep_regSw n0 z r : lin3xg0_reg.regSw n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof.
 unfold lin3xg0_reg.regSw. destruct (lin3xg0_reg.swT n0 z r) eqn:A;[intros _;exact (keep_sw n0 z r A)|].
 destruct (lin3xd7_reg.lowLevelT n0 z r) eqn:B;[intros _;exact (keep_low n0 z r B)|exact (keep_allW n0 z r)].
Qed.
Theorem keep_high n0 z r : lin3xh1_reg.highT n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof.
 intro H. apply keep_new;[|into H]. unfold lin3xh1_reg.highT in H. cbv zeta in H. do 5 (apply both in H;destruct H as (H & _)). apply both in H. exact (stop_no0 _ _ (proj2 H)).
Qed.
Theorem keep_allH n0 z r : lin3xh1_reg.allH n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof. unfold lin3xh1_reg.allH. destruct (lin3xh1_reg.highT n0 z r) eqn:E;[intros _;exact (keep_high n0 z r E)|exact (keep_allR n0 z r)]. Qed.
Theorem keep_shT n0 z r : lin3xi9_reg.shT n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof.
 intro H. apply keep_new;[|into H]. unfold lin3xi9_reg.shT in H. cbv zeta in H. do 4 (apply both in H;destruct H as (H & _)).
 destruct (modT (level (S n0)) 2) eqn:A;[exact (no0 _ 1 A)|exact (no0 _ 2 H)].
Qed.
Theorem keep_allS n0 z r : lin3xi9_reg.allS n0 z r=true -> allR2 n0 z (Reg r)=true.
Proof.
 unfold lin3xi9_reg.allS. destruct (lin3xi9_reg.shT n0 z r) eqn:A;[intros _;exact (keep_shT n0 z r A)|].
 destruct (lin3xg0_reg.swT n0 z r) eqn:B;[intros _;exact (keep_sw n0 z r B)|exact (keep_allR n0 z r)].
Qed.
