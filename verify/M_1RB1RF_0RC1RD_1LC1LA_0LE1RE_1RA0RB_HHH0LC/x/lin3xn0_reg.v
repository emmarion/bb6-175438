From BusyCoq Require BB62 TM.
From L3 Require lin3xg0_reg lin3i22_rear lin3v05_end lin3x32_frame lin3ex4_pass lin3e787_stop lin3e699_guard lin3e700_space lin3e712_rest lin3e714_train lin3e715_saved lin3e504_hist lin3e91_chain lin3f01_site lin3f27_link lin3v08_fold lin3v09_site lin3v15_turn lin3v21_cthree lin3w26_lean lin3w48_c_w16_fold lin3xn0_fold lin3e395_band lin3xm2_reg lin3xi2_reg lin3xk0_kid lin3y04_level lin3xe2_reg.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import Arith List ZArith Lia.
Import ListNotations.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e659_bound lin3e93_sweep.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e712_rest lin3e35_kap lin3e91_chain.
From L3 Require Import lin3w48_fast lin3y03_num lin3y03_level.
From L3 Require Import lin3xh0_reg.
Local Open Scope nat_scope.
(* lin3xn0_reg: CrossThree WITH THE LEAN HEAD ON THE FOLD (15/4 < R <= 60/13) as a branch of the regular checker.  n0 = level - 5, z = level - 7; the level value is formed inside.
   The stop label gS r is IGNORED (the band is tested from the numbers); roots and rows as lin3xg0_reg.rowR takes them.  Law: lin3xn0_fold.three_reading_fold_lean, any level, any parity. *)
Definition stopF (k:nat) (Q:Z) : bool := stopT k ThreeLean Q.
Definition leanF (n0 z:nat) (r:RegLevel) : bool := let k:=level (S n0) in
 modT k 3 &&& sizeT k z r &&& stopF k (gQ r) &&& rootT k (gR r) (gC r) &&& lin3xg0_reg.rowR k z r.
Section S.
Local Opaque lastTurn previousGaps upperP lin3e714_train.limit wideMarker.
Theorem lean_stop_pass n0 z : let n:=S n0 in let k:=level n in k=z+7 -> 1<=z -> k mod 4=3 -> stopP k ThreeLean ->
 exists M fr qe h,lin3ex4_pass.both n M fr qe /\ lin3ex4_pass.sizeP n z M fr qe h.
Proof.
 intros n k Kz Z1 M3 SP. set (q:=lastTurn k). assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold k,level in Kz;lia).
 pose proof (lin3v15_turn.turns_four_any n z Kz) as U2. pose proof (lin3ex4_pass.cap_fold n0 z M3 N4) as Cap. fold n in Cap.
 destruct (lin3e715_saved.saved_gaps k q K) as (Len & _). cbv zeta in Len.
 cbn [stopP] in SP. cbv zeta in SP. destruct SP as (St & E1 & E2). fold q in St,E1,E2.
 assert (Sz:lin3ex4_pass.sizeP n z (lin3e395_band.initial_width (S n) (Fb1R (S n))) lin3f27_link.F1 (lin3xn0_fold.qeTLF n) (18+4*q+2)).
 { apply (lin3ex4_pass.size_of n z _ _ _ 2 (3*PK k+10) 8);[clear;lia|discriminate| | | | | |exact Cap];
   unfold lin3xn0_fold.qeTLF;cbv zeta;fold k q;change (turnsLeft (S n) (18+4*q+2)) with (lin3v08_fold.uT n);clear;lia. }
 assert (Rm:lin3xn0_fold.qeTLF n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+2<=lin3e714_train.limit (upperP k)).
 { destruct Sz as (_ & Hh & (W1 & W2) & _). exact (proj2 (proj2 (proj2 (lin3w48_c_w16_fold.occ_sizes n z _ _ Kz Hh W1 W2)))). }
 do 4 eexists. split;[|exact Sz].
 pose proof (lin3w26_lean.lean_three n K St E1 E2) as Lb.
 apply (lin3ex4_pass.read_both n lin3e787_stop.CrossThree _ _ _ K St (proj1 Lb)). unfold lin3ex4_pass.readR. cbv zeta. intros rear c Ts. fold k q. rewrite <-Len in Rm|-*.
 exact (lin3xn0_fold.three_reading_fold_lean n rear c M3 K St Lb U2 ltac:(clear - Rm;fold k q;lia) Ts).
Qed.
End S.
Local Notation entry n0 z := (lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk (S n0) z)).
Theorem lean_level n0 z r (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> leanF n0 z r=true ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H. unfold leanF in H. cbv zeta in H. apply both in H. destruct H as (H & Rw). apply both in H. destruct H as (H & Ro). apply both in H. destruct H as (H & St).
 apply both in H. destruct H as (Mk & Sz). unfold modT in Mk. apply Nat.eqb_eq in Mk.
 pose proof Sz as Sz'. unfold sizeT in Sz'. do 7 (apply both in Sz';let A:=fresh "A" in destruct Sz' as (Sz' & A)). apply Nat.eqb_eq in Sz'. apply Nat.leb_le in A5.
 assert (K:7<=level (S n0)) by (clear - Sz';lia). destruct (stop_ok _ ThreeLean _ K St) as (VQ & SP).
 exact (lin3xg0_reg.step_of_stop n0 z r src Start Nx Sz Ro Rw VQ (lean_stop_pass n0 z Sz' A5 Mk SP)).
Qed.
(* the branch put over any base checker, and over the widest one, lin3xm2_reg.allR3 *)
Definition leanOver (base:nat->nat->anyLevel->bool) (n0 z:nat) (t:anyLevel) : bool :=
 match t with Reg r => if leanF n0 z r then true else base n0 z t | _ => base n0 z t end.
Definition allR4 : nat->nat->anyLevel->bool := leanOver lin3xm2_reg.allR3.
Theorem over_level base n0 z t (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> leanOver base n0 z t=true ->
 (base n0 z t=true -> exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst) ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof.
 intros Start Nx H B. destruct t as [r|r|r];cbn [leanOver] in H;try exact (B H).
 destruct (leanF n0 z r) eqn:E;[exact (lean_level n0 z r src Start Nx E)|exact (B H)].
Qed.
Theorem all_levelR4 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> allR4 n0 z t=true -> level (S n0) mod 4<>0 ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt (S n0) (S z) false (lin3v05_end.Wk (S (S n0)) (S z)) dst.
Proof. intros Start Nx H M. exact (over_level _ n0 z t src Start Nx H (fun B=>lin3xm2_reg.all_levelR3 n0 z t src Start Nx B M)). Qed.
Lemma lean_route n0 z r : leanF n0 z r=true -> level (S n0) mod 4=3.
Proof. intro H. unfold leanF in H. cbv zeta in H. do 4 (apply both in H;destruct H as (H & _)). unfold modT in H. exact (proj1 (Nat.eqb_eq _ _) H). Qed.
Theorem all_lineR4 n0 z t (src:Q*tape) : c0 -[tm]->+ src -> entry n0 z src -> allR4 n0 z t=true -> level (S n0) mod 4=0 ->
 exists dst,src -[tm]->+ dst /\ lin3x32_frame.lineEntry (S n0) z dst.
Proof.
 intros Start Nx H M. refine (lin3xm2_reg.all_lineR3 n0 z t src Start Nx _ M). unfold allR4 in H. destruct t as [r|r|r];cbn [leanOver] in H;try exact H.
 destruct (leanF n0 z r) eqn:E;[pose proof (lean_route n0 z r E) as X;rewrite M in X;discriminate X|exact H].
Qed.
(* KEEP: nothing of the base is lost; the branch is inside *)
Theorem over_keep base n0 z t : base n0 z t=true -> leanOver base n0 z t=true.
Proof. intro H. destruct t as [r|r|r];cbn [leanOver];try exact H. rewrite H. destruct (leanF n0 z r);reflexivity. Qed.
Theorem keep_allR3 n0 z t : lin3xm2_reg.allR3 n0 z t=true -> allR4 n0 z t=true.
Proof. exact (over_keep _ n0 z t). Qed.
Theorem keep_leanF n0 z r : leanF n0 z r=true -> allR4 n0 z (Reg r)=true.
Proof. intro H. unfold allR4. cbn [leanOver]. rewrite H. reflexivity. Qed.
