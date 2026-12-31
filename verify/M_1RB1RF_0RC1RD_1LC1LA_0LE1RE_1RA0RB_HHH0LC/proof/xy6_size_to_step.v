(* 2 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import e136_to_e608_balance e38_to_e239_charge b2_to_s3_walk c5_to_f84_kind d0_to_e18_cycle e112_to_e216_room e131_to_f79_base
 e209_to_zq_tail e242_to_f44_endv e270_to_e615_leaf e556_to_i44_tape e623_to_w03_size e768_to_ya5_kstop e84_to_e734_frozen ex1_to_ya1_cond
 e22_to_e57_ev e415_to_e415_join e225_to_e226_exit e201_to_e203_parent e74_to_e96_ind f80_to_zh8_top ex6u_to_xz5_up e573_to_e601_four
 e121_to_e202_path e134_to_i06_rear f02_to_f02_last.
From L3 Require lin3e93_sweep lin3e221_loop lin3e742_level lin3r_rules.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3f85_top.
(* At the start of a line the height minus one fixes the width of the
   short suffix. The only other datum from the child is its kind. *)
Import lin3e112_join lin3e714_reserve lin3e93_sweep lin3e112_cls lin3r_rules lin3f28_entry lin3h80_last lin3h23_blank lin3e136_frz.
Local Opaque p4.
Theorem paid_end m obj len st r X k v b : let res:=lin3v19_floor.resOf m in
 Nat.even m=false -> lin3e25_body.Fin (obj 0inf) -> lin3f79_base.StepOKL (scE m) obj len st ->
 (1<=r)%Z -> (0<=X)%Z -> margin r X k (exitHead 0 k) (S v) b st ->
 (Z.of_nat len<=2*p4 (S v+9))%Z -> lin3v17_lsize.lineWin m v ->
 exists dst,leftC m (obj 0inf) -[tm]->+ dst /\ lin3v19_floor.lineStart m dst.
Proof.
 intros res Odd Fin HS Hr HX HM Len Hy. pose proof (lin3v19_floor.line_high m v Hy) as Lo. fold res in Lo.
 (* the reserve of the opening is above everything that the parent takes *)
 assert (Low:3*qE m+7<=res).
 { destruct (lin3i25_sizes.farE_balance (lin3e221_loop.level m) (lin3e226_space.exitSize m) m
     ltac:(pose proof (lin3i25_sizes.exit_ten m);lia)) as (E & _).
   pose proof (proj1 (proj2 (proj2 (lin3e226_space.exit_scale m)))) as D. unfold lin3e218_return.depth,lin3e203_parent.sizeV,lin3e201_apply.t0 in D.
   rewrite lin3e84_seq.lp_S in D. unfold res,lin3v19_floor.resOf. lia. }
 pose proof (lin3e216_room.compare_p4 _ _ Low) as C. pose proof (four_pos res) as P0.
 pose proof (lin3e216_room.compare_p4 (res+6) (S v-15) ltac:(lia)) as Up. rewrite p4plus in Up. change (p4 6) with 4096%Z in Up.
 destruct (margin_end r X k (S v) b st Hr HX ltac:(lia) HM) as (_ & _ & _ & _ & HE & ((Lg & Hg) & _) & _).
 destruct (short_tail r X k v b st HM) as (d & D & Tape).
 destruct (child_gap m obj len st d _ Odd Fin HS HE ltac:(lia) Tape (finite_line k v)) as (dst & h & Run & Hh & Gap).
 exists dst. split;[exact Run|]. exists h,k,v. split;[exact Gap|]. split;[unfold lin3e218_space.ample;fold res;lia|]. split;[|exact Hy].
 pose proof (lin3e216_room.compare_p4 res (S v) ltac:(lia)). replace (v+12) with (S v+9+2) by lia. rewrite (p4plus (S v+9) 2).
 change (p4 2) with 16%Z. rewrite lin3f81_top.p4_nine in *. lia.
Qed.
End lin3f85_top.

Module lin3xy6_step.
Import lin3r_rules lin3b2_rle lin3e20_zone lin3e221_loop lin3e626_kind lin3f27_link lin3f49_tail.
Local Opaque lin3e699_guard.lastTurnO.
(* Behind the contact all children are alike, level 4 included. The child
   crosses the suffix, its parent dies and leaves the start of a line, and
   that goes to its tenth visit. *)
Theorem child_end n R mid :
 let k:=level n in let T:=lin3e38_lvl.PL k (2+n) in let P:=PEof (Pnx T) in
 let lo:=lin3v19_hbot.baseH k T in let hi:=13*T in
 Nat.even (S n)=false -> tailAt (tailWidth n) R ->
 lin3xt6_route.meets false (S n) (lin3zh8_top.past false T lo hi) (den R) mid ->
 exists dst,mid -[tm]->+ dst /\ lin3e623_top.tenth true (S n) (tailWidth (S n)) dst.
Proof.
 intros k T P lo hi Odd (kind & N & Tail0 & Range) (X & (o1 & l1 & s & Run1 & -> & h & b0 & H & M1) & Fin & ->).
 set (r:=Z.of_nat P). assert (Rr:(1<=r)%Z) by (unfold r,P,PEof;lia).
 assert (K:k=n+4) by (unfold k,level;lia).
 destruct (proj1 (lin3v05_end.end_facts (S n) N Range)) as (N128 & NP & Lim). change (N+2<=P) in NP. pose proof (Lim:21*T+N+5<=_) as Room.
 destruct (lin3v05_band.level_prices k n K) as (HF & HT & _ & _ & _ & Up & Next & Few). fold T in HT,Next.
 pose proof (lin3v17_lsize.top_heights (S n)) as Heights. cbv zeta in Heights. change (level (S n)) with (S k) in Heights.
 pose proof (lin3e742_level.next_qE n) as Q. fold k in Q.
 destruct Range as (NL & NU). fold k T in NL,NU. unfold lo,hi,lin3v19_hbot.baseH in *.
 assert (Done:forall y,2*T+4*lin3e35_kap.P0K k+16+7*T+26+N<=y<=20*T+31+N ->
   lin3v17_lsize.lineWin (S n) (y-1)).
 { intros y Y. unfold lin3v17_lsize.lineWin. cbv zeta. change (level (S n)) with (S k). lia. }
 clear Few.
 destruct (lin3f84_kind.far_end_d4 r P kind 0 h b0 N s R Rr
   ltac:(unfold lin3e740_train.trainRoom;lia) (Nat.le_0_l 1) Tail0 M1)
   as (o3 & l3 & st & k0 & y & b & Run3 & E & M3 & Sz & L3).
 pose proof (Done y ltac:(lia)) as Hy. destruct y as [|v];[lia|]. replace (S v-1) with v in Hy by lia. rewrite <-E in Fin |- *.
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run1 Run3) as Run.
 pose proof (p4_nonneg P) as X.
 assert (Line:exists c,lin3e112_join.leftC (S n) (o1 (o3 0inf)) -[tm]->+ c /\ lin3v19_floor.lineStart (S n) c).
 { refine (lin3f85_top.paid_end (S n) (fun x=>o1 (o3 x)) _ st _ _ k0 v b Odd _ Run Rr X M3 _ Hy).
   - exact Fin.
   - pose proof (lin3e112_join.wc_rep (S n)) as HRp.
     pose proof (lin3f81_top.len_between _ _ _ _ _ _ _ _ _ _ _ HRp
       (lin3f79_base.StepOKL_law _ _ _ _ _ _ Run1 HRp) Rr X M1) as L1.
     pose proof (lin3e216_room.compare_p4 (h+9) (S v+9) ltac:(lia)) as P1.
     pose proof (lin3e216_room.compare_p4 h (S v+9) ltac:(lia)) as P2.
     clear -L1 L3 P1 P2. lia. }
 destruct Line as (c & Open & Start). destruct (lin3x06_line.line_ready (S n) c Odd Start) as (dst & Down & Ten).
 exists dst. exact (conj (progress_trans _ _ _ _ Open Down) Ten).
Qed.
End lin3xy6_step.
