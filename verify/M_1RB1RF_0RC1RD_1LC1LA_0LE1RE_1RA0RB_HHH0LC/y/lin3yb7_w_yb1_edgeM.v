(* lin3yb7_w_yb1_edgeM (stage lin3yb1): EVERY ROOT OF THE LINE AS A LAW OVER MAPS, lin3yb1_stepM.rootLawE.  k = level N = 1 mod 4, k >= 9, m = rootM k, start rootS k, X = 4^P, P = upperP k.
   edge_lawM : C = 4m+15 with 15 A <= 352 X (A = 12P+16+4 rootX): the root visits row two once more (M before, M1 after); lin3yb1_edge1.edge_refusal and the foot of lin3yb7_w_yb1_edge5 over maps.  The low root (2 rootX <= 11 X) is a case of it.
   root_any  : every root not rootT = 3 with 15 A <= 352 X has a law that leaves the rows as they are, the root row at most 3P+10 deeper than rowGrow.   No root is left over.
   No level, no step bound, not a statement that the machine never halts. *)
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith NArith ZArith Bool Lia.
From L3 Require lin3e9_unit lin3e38_lvl lin3e105_skel lin3e93_sweep lin3e257_measured lin3e257_budget lin3e259_index lin3e505_clock lin3e573_order lin3e570_row lin3e714_train lin3e725_tag lin3e729_slots lin3e772_index lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h15_e505_clock lin3h15_e505_pay lin3h17_e546_gate lin3h17_e512_turn lin3h22_values lin3h70_root lin3h92_meter lin3e41_fin lin3x03_mid lin3x03_root lin3x08_root lin3x08_ready lin3xf3_root lin3xf3_num lin3xf3_amount lin3xx9_root lin3yb7_w_xx9_cover lin3ya7_exit lin3ya7_step lin3ya7_roots lin3yb1_own lin3yb1_root lin3yb1_low lin3yb1_mread lin3yb1_mlaw lin3yb1_mroot lin3yb1_line2 lin3yb7_w_yb1_line5 lin3yb7_w_yb1_line8 lin3yb1_edge1 lin3yb1_edge2 lin3yb7_w_yb1_edge5 lin3yb1_ladder3 lin3xy3_cover lin3xy2_step lin3xy2_low lin3yb1_stepM.
From L3 Require Import lin3b2_rle lin3e41_tow lin3e20_zone lin3e35_kap lin3e221_loop lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation markerAt := lin3e259_index.markerAt.
Local Notation FE := lin3f27_link.FE.
Local Notation d0 n := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation upn n := (upperP (level n)).
Local Notation rootC := lin3yb1_own.rootC.
Local Notation rootM := lin3yb1_own.rootM.
Local Notation rootT := lin3yb1_own.rootT.
Local Notation rootX := lin3yb1_root.rootX.
Local Notation rootS := lin3yb1_root.rootS.
Local Notation slack := lin3yb1_mlaw.slack.
Local Notation edge3 := lin3yb7_w_yb1_edge5.edge3.
Local Notation rootLawE := lin3yb1_stepM.rootLawE.
Local Notation visitedMap := lin3xy2_low.visitedMap.
Local Notation xE N m := (@lin3h15_e505_pay.exitPay true (level N) (lin3x03_mid.cutDate m 3) (S (S (2*m+4+2)))).
(* the visit of row two by the root, over maps *)
Notation rootSees N m := (visitedMap (Pnx (upperP (level N))) (lin3e570_row.rowIn (lin3e41_fin.d3K (level N) 0 0 0) (@lin3h22_values.amountAt true (level N) 0) (S m))) (only parsing).
Theorem edge_refusalM n m (M M1:list run->list run) : 7<=level n -> level n<=16*m+43 -> lin3yb1_edge1.edgeRootAt n m ->
 (forall Q,Q<lin3x03_mid.cutDate m 3 -> lin3h05_origin.roomAtO true n Q) -> rootSees n m M M1 ->
 forall (FbN:N) X (c:Q*tape),lin3w09_root.callEnd n m FbN [] (M X) c -> exists dst,c -[tm]->* dst /\ lin3x03_root.atRefusalV n (S (lin3x03_mid.cutDate m 3)) (lin3xf3_root.thirdRow n m) FbN [] (M1 X) dst.
Proof.
 intros K HD At3 Room Vis FbN X c (T1 & post1 & Fr & Y & W2). pose proof At3 as (Lim & Over & Price & Rt & Late).
 destruct (lin3x03_root.root_quietC n m 3 ltac:(clear;lia) HD K Lim Room FbN T1 post1 c Y Fr) as (c1 & R1 & (Far & O & Fu & _)).
 rewrite (lin3xf3_root.third_row n m) in Far,O,Fu.
 destruct (Vis X) as (w & T2 & Act & End).
 pose proof (lin3xf3_amount.over_amountL (level n) 0 0 0 (S m) K ltac:(apply Lim;unfold lin3x03_mid.cutDate;clear;lia)) as Amt.
 replace (2*S m+4) with (2*m+4+2) in Amt by (clear;lia). replace (2*m+4+2-2) with (2*m+4) in Amt by (clear;lia).
 rewrite <-Amt in Act.
 destruct (lin3yb1_edge1.edge_step n m K HD Lim Over Price Rt Late FbN T1 post1 c1 _ T2 w Far Fu W2 Act) as (c2 & R2 & F2 & S2).
 assert (O2:lin3e505_clock.ordinary (S (lin3x03_mid.cutDate m 3)) (lin3xf3_root.thirdRow n m)).
 { pose proof (@lin3h15_e505_clock.next_ordinary true (level n) _ _ O) as N. rewrite (@lin3h17_e512_turn.restart_fields true) in N. exact N. }
 destruct (lin3x08_root.ready_refusal n (S (lin3x03_mid.cutDate m 3)) (lin3xf3_root.thirdRow n m) K (lin3yb1_edge1.edge_root_ready n m K At3) FbN T2 w c2 [] (M1 X) ltac:(clear;lia) O2 S2 F2 End) as (dst & R3 & At).
 exists dst. split;[|exact At].
 exact (evstep_trans _ _ _ _ R1 (progress_evstep _ _ _ (progress_evstep_trans _ _ _ _ R2 R3))).
Qed.
Theorem edge_lawM N m (M M1:list run->list run) : let C:=lin3x03_mid.cutDate m 3 in 7<=level N -> level N<=16*m+43 ->
 lin3yb7_w_yb1_edge5.edgeR N m -> (forall Q,Q<C -> lin3h05_origin.roomAtO true N Q) -> rootSees N m M M1 ->
 rootLawE (slack N) N m (S C) (2*m+8) (fun X=>lin3e20_zone.trailRuns [lin3yb1_edge2.edgeGap N m] X) (FE,3) M M1.
Proof.
 intros C K7 HD (Th & X0) Room Vis. pose proof Th as (Lim & Over & Price & Wd & LateC). pose proof Price as (Odd & _ & Cap).
 pose proof (lin3yb1_edge1.edge_root_ready N m K7 Th) as Rd. fold C in Rd,LateC,Lim,Over,Price,Odd,Cap.
 assert (Mk:markerAt 2 C=2*m+8 /\ markerAt 2 (S C)=2*m+8 /\ S C/2=2*m+8).
 { unfold C,lin3x03_mid.cutDate,lin3e259_index.markerAt. split;[|split];symmetry;[apply (Nat.div_unique _ 2 _ 0)|apply (Nat.div_unique _ 2 _ 1)|apply (Nat.div_unique _ 2 _ 0)];clear;lia. }
 destruct Mk as (Mk & Mk1 & Hf).
 assert (EC:2*(2*m+4+2)+3=C) by (unfold C,lin3x03_mid.cutDate;clear;lia).
 assert (Sl:lin3e105_skel.rN (lin3yb1_edge2.edgeGap N m)=3 /\ (lin3e93_sweep.p4 (upn N)<=Z.of_N (lin3yb1_edge2.edgeGap N m)<=64*lin3e93_sweep.p4 (Pnx (upn N)))%Z).
 { apply (lin3yb1_edge2.edge_slot N m K7);rewrite EC;[exact Lim|exact X0|exact Wd]. }
 assert (Pb:512<=upn N) by (pose proof (proj1 (lin3e38_lvl.regPL (level N) 1 ltac:(clear - K7;lia))) as B;change (lin3e38_lvl.PL (level N) 1) with (upn N) in B;revert B;generalize (upn N);clear;intros;lia).
 pose proof (lin3yb1_edge2.edge_read (upn N) _ Pb (proj1 Sl) (proj2 Sl)) as Rdg.
 split;[rewrite <-Mk1;exact Rd|]. split;[rewrite Hf;clear;lia|]. split.
 { apply (lin3ya7_roots.tags_first N C (2*m+8) K7);[unfold C,lin3x03_mid.cutDate;clear;lia|]. intros j J. destruct (lin3h70_root.bottom_readyL true (level N) K7) as [V _]. rewrite Mk in Cap.
   refine (Z.le_trans _ _ _ (lin3e573_order.mark_order (d0 N) (r0 N) C j C (2*m+8) (proj1 V) (proj1 (proj2 (proj2 V))) _ _ (le_n _) _) Cap);unfold C,lin3x03_mid.cutDate;clear - J;lia. }
 split;[|exact (lin3yb1_stepM.footE_X _ _ _ _ _ (lin3yb1_mlaw.foot_read N (S C) (2*m+8) _ FE 1 ltac:(rewrite Hf;apply le_n) Rdg ltac:(clear;lia)))].
 intros FbN X c H. destruct (edge_refusalM N m M M1 K7 HD Th Room Vis FbN X c H) as (dst & Run & At). exists dst. split;[exact Run|]. rewrite <-Mk1. exact At.
Qed.
(* A LAW THAT LEAVES THE ROWS AS THEY ARE *)
Definition rootKeeps (N:nat) : Prop := exists ex h Br f,ex<=3*upn N+10 /\ forall M:list run->list run,rootLawE ex N (rootM (level N)) (rootS (level N)) h Br (f,3) M M.
Section Root.
Variables (N z:nat).
Local Notation k := (level N).
Hypothesis Kz : k=z+7.
Hypothesis K9 : 9<=k.
Hypothesis K41 : k mod 4=1.
Let K7 : 7<=k. Proof. clear - K9. lia. Qed.
Let P512 : 512<=upn N. Proof. pose proof (proj1 (lin3e38_lvl.regPL k 1 ltac:(clear - K7;lia))) as B. change (lin3e38_lvl.PL k 1) with (upn N) in B. revert B. generalize (upn N). clear. intros. lia. Qed.
Lemma keeps_law h Br f : lin3ya7_step.rootLaw N (rootM k) (rootS k) h Br (f,3) -> rootKeeps N.
Proof. intro RL. exists 0,h,Br,f. split;[clear;lia|]. intro M. exact (lin3yb1_stepM.lawE_M _ _ _ _ _ _ _ _ (lin3xy2_step.law_map _ _ _ _ _ _ M RL)). Qed.
Lemma keeps_deep : rootS k=S (rootC k) -> lin3yb1_mroot.lawful N -> rootKeeps N.
Proof.
 intros Es (Br & f & RL). exists (slack N),(S (rootC k)/2),Br,f. split;[unfold lin3yb1_mlaw.slack;clear - P512;lia|]. intro M. rewrite Es. exact (lin3yb1_stepM.lawE_X _ _ _ _ _ _ M RL).
Qed.
Lemma keeps_extra : lin3yb1_root.ROOT_extra k -> rootKeeps N.
Proof.
 intro Rx. pose proof (lin3yb7_w_xx9_cover.extra_facts N K9 K41 Rx) as Fx. pose proof (proj1 (proj2 Fx)) as O.
 pose proof (lin3yb1_own.own_big N _ Kz K9) as Bg. pose proof (lin3yb1_own.own_date N _ Kz K9) as (Ed & T3). pose proof (lin3yb1_own.own_eq N _ Kz K9) as Ec. pose proof (lin3yb1_own.own_depth N _ Kz K9) as HD.
 assert (T13:rootT k=1 \/ rootT k=3).
 { pose proof (Nat.div_mod (rootC k) 2 ltac:(discriminate)) as D. rewrite O in D. clear - D Ec T3. lia. }
 assert (Es:rootS k=S (rootC k)) by (destruct Rx as (_ & Np & _);unfold lin3yb1_root.rootS;destruct (lin3yb1_root.pays_dec k) as [Py|_];[contradiction|reflexivity]).
 pose proof (lin3xx9_root.law_extra N (rootM k) (rootT k) T13 K7 HD) as LX. cbv zeta in LX. rewrite <-Ed in LX.
 destruct (LX Fx Bg (fun q H=>lin3yb1_own.own_room N _ Kz K9 K41 q (Nat.lt_le_incl _ _ H))) as (f & RL).
 do 4 eexists. split;[|intro M;rewrite Es;exact (lin3yb1_stepM.lawE_G _ _ _ _ _ _ _ M RL)]. clear - P512. lia.
Qed.
Theorem root_any QE : rootS k<=QE -> (valueAt (d0 N) (r0 N) QE 0<=lin3e9_unit.AP (upperP k))%Z -> rootKeeps N \/ edge3 k.
Proof.
 intros Late Zq. destruct (lin3yb1_root.root_cover N _ Kz K9 K41 QE Late Zq) as [(h & Br & f & RL)|G];[left;exact (keeps_law h Br f RL)|].
 assert (Ms:lin3yb7_w_yb1_line5.missing k -> rootKeeps N).
 { intro Ms. apply (keeps_deep (lin3yb7_w_yb1_line5.miss_start _ Ms)). destruct Ms as [Ms|Ms];[exact (lin3yb1_mroot.miss_odd N _ Kz K9 K41 Ms)|exact (lin3yb1_mroot.miss_even N _ Kz K9 K41 Ms)]. }
 destruct G as [G|[G|[G|[G|(T3 & Np & Cap)]]]];[left;exact (keeps_extra G)|left;exact (Ms (or_introl G))|left;exact (Ms (or_intror G))| |].
 - left. destruct (lin3xy3_cover.occ_one_law N _ Kz K9 K41 G) as (h & Br & f & RL). exact (keeps_law h Br f RL).
 - destruct (Z_le_gt_dec (15*lin3e772_index.chargeAt (upperP k) (rootX k)) (352*4^Z.of_nat (upperP k))) as [H|H];[right;exact (conj T3 (conj Np H))|left].
   apply keeps_deep;[|exact (lin3yb1_ladder3.high_three N _ Kz K9 K41 T3 Cap (Z.gt_lt _ _ H))].
   unfold lin3yb1_root.rootS. destruct (lin3yb1_root.pays_dec k) as [Py|_];[contradiction|reflexivity].
Qed.
End Root.
