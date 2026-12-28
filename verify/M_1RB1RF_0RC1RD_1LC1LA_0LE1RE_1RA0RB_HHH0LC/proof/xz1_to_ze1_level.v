(* 6 former files, each a module of its old name. *)
From Coq Require Import Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_s3_walk c5_to_xv5_slot d0_to_e18_cycle e110_to_e766_turn e131_to_f79_base e134_to_i06_rear e221_to_e308_gate e235_to_x75_room
 e237_to_xx0_contact e270_to_e615_leaf e318_to_i23_rows e39_to_w48_pow e445_to_i49_final e450_to_xw2_fold e478_to_e478_gen e556_to_i44_tape e573_to_e601_four
 e623_to_w03_size e724_to_xv5_poly e764_to_ya6_gone e768_to_ya5_kstop e83_to_e105_model ex1_to_ya1_cond ex4_to_xp0_read ex6u_to_xz5_up f10_to_f10_stage
 f80_to_xv9_deep v06_to_x47_face v20_to_ya5_stops xe2_to_xy4_adic xv5_to_yb1_mroot xy2_to_xz1_pass xy6_size_to_step.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.

Module lin3xz1_grow.
(* The deadline multiplied by (width + 7) pays for the row,
   an extra visit and the credit needed by the next row. This works
   for the child as well as for pinch and fold. *)
(* With m visits at price P, charge m*(P+7).  Sending u visits up
   leaves floor((u-9)/4) visits at price 4P+8.  The difference pays
   for the row, including a possible extra visit. *)
Import List Arith Lia ZArith lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state ListNotations.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque lin3e671_law.rootDate lin3e584_row.profile.
Definition credit k j := rM k j*(dP (rD k j)+7).
Lemma row_budget k j b : let u:=rU k j in let m:=rM k j in let P:=dP (rD k j) in
 let v:=lin3xu0_state.lim k j b in 6<=k -> j+5<=k ->
 v/2+(v-u)*(P+3)+u/2+3*P+10+1+credit k (S j)<=credit k j.
Proof.
 intros u m P v K J. unfold credit. rewrite lin3xu0_row.row_next_size by lia.
 assert (V:u<=v<=S m).
 { pose proof (proj1 (lin3xu0_row.date_stop k j K)).
   unfold v,u,m,lin3xu0_state.lim. destruct b;lia. }
 assert (A:4*rM k (S j)+8<=u).
 { change (rM k (S j)) with (lin3e565_tail.thirdLength u).
   unfold lin3e565_tail.thirdLength.
   pose proof (lin3xw3_low.date_floor6 k j K J) as F. fold u in F.
   pose proof (Nat.Div0.mul_div_le (u-9) 4). lia. }
 exact (lin3v06_grow.charge u v m P _ 1 (proj1 V) (proj2 V) A ltac:(lia)).
Qed.
Lemma read_budget k j c b : 6<=k -> j+5<=k ->
 lin3xz1_state.readHeight k j c b+credit k (S j)<=credit k j.
Proof.
 intros K J. pose proof (row_budget k j b K J) as B. cbv zeta in B.
 assert (V:rU k j<=lin3xu0_state.lim k j b).
 { pose proof (proj1 (lin3xu0_row.date_stop k j K)). unfold lin3xu0_state.lim. destruct b;lia. }
 pose proof (lin3v06_grow.row_cap (rD k j) (lin3xu0_row.rR k j) _ _ V) as R.
 unfold lin3xz1_state.readHeight,lin3xz1_state.xrowG. destruct (b && negb c)%bool;lia.
Qed.
Lemma first_credit n i : level n=i+6 ->
 let k:=level n in credit k 0<=15*dP (lin3e584_row.profile k i).
Proof.
 intros K k. pose proof (lin3v06_coarse.level_system6 n i K) as S0. cbv zeta in S0. fold k in S0.
 destruct (lin3v05_band.top_price k i K) as (D & T & _). cbv zeta in D,T.
 set (F:=4^(4+i)) in *. assert (M:6*rM k 0<=5*F).
 { change (rM k 0) with (S (lin3e668_law.finalCall (rootDate k))). unfold lin3e668_law.finalCall.
   pose proof (Nat.Div0.mul_div_le (rootDate k-12) 4). lia. }
 assert (P:dP (rD k 0)+7<=18*lin3e35_kap.PK k).
 { change (dP (rD k 0)) with (Pnx (Pnx (lin3e35_kap.PK k))). unfold Pnx,lin3e35_kap.PK. lia. }
 pose proof (Nat.mul_le_mono _ _ _ _ M P) as L.
 rewrite <-Nat.mul_assoc,<-Nat.mul_assoc in L.
 replace (F*(18*lin3e35_kap.PK k)) with (18*(F*lin3e35_kap.PK k)) in L by ring.
 unfold credit. clear - T L. lia.
Qed.
Lemma last_credit k i : k=i+6 -> 10*dP (lin3e584_row.profile k i)<=credit k (2+i).
Proof.
 intro E. assert (M:10<=rM k (2+i)).
 { change (rM k (2+i)) with (lin3e565_tail.thirdLength (rU k (1+i))). unfold lin3e565_tail.thirdLength.
   pose proof (lin3xw3_low.date_floor6 k (1+i) ltac:(lia) ltac:(lia)). apply Nat.div_le_lower_bound;lia. }
 unfold credit. apply Nat.mul_le_mono;[exact M|]. apply Nat.le_add_r.
Qed.
Theorem grow_all n0 i g : let k:=level (S n0) in k=i+6 ->
 g+credit k (2+i)<=credit k 0 -> g<=9*dP (lin3e584_row.profile k i).
Proof.
 intros k E B. pose proof (first_credit (S n0) i E) as U. cbv zeta in U. fold k in U.
 pose proof (last_credit k i E). lia.
Qed.
End lin3xz1_grow.

Module lin3ze1_cover.
(* The child, pinch and fold share the same states, descent and
   rule for raising a deadline. The return walks use different
   registers. This section closes the pinch and fold cases. *)
Import lin3xy4_cut lin3r_rules lin3e221_loop lin3e41_tow lin3e20_zone lin3xu0_state lin3xv4_state lin3xv6_cover lin3xz1_state.
Local Notation rD := lin3xu0_row.rD.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation FV := lin3f27_link.FV.
Local Opaque lin3e227_upper.tollL lin3e570_row.rowPrice lin3e671_law.rootDate.
Lemma date_le k j : 6<=k -> rU k j<=rM k j. Proof. intro K. exact (proj1 (lin3xu0_row.date_stop k j K)). Qed.
(* A carry requires a multiple of four. The final row has date 49,
   so there is always a next row. Its deadline can be increased even
   at a tie, because the sending row ensures the next toll is paid. *)
Definition CarryOK k j st : Prop :=
 raisedOK k (S j) /\ canRaise k (S j) /\ forall b f,nextFront k j b f st<>FV.
Theorem up_any k j st : 6<=k -> j+5<=k -> xFact k j st -> xCarry st=true ->
 j+6<=k /\ CarryOK k j st.
Proof.
 intros K J G Ec. destruct (sends _ _ _ G Ec) as (B & Rs & Nv).
 split.
 - destruct (Nat.eq_dec (j+5) k) as [E|N];[|lia].
   rewrite (lin3xw3_low.last_date k j K E) in B. discriminate.
 - split;[exact Rs|]. split;[|exact Nv].
   destruct (Nat.eq_dec (rU k (S j)) (rM k (S j))) as [E|N].
   + right. rewrite E. destruct (shape _ _ _ G) as [->|(Lt & _)];[discriminate Ec|].
     exact (lin3xz2_num.rise k j K ltac:(lia) B Lt).
   + left. pose proof (date_le k (S j) K). lia.
Qed.
Lemma next_allowed k j st b f : 6<=k -> j+5<=k -> xFact k j st ->
 allowed k (S j) (xCarry st) (nextFront k j b f st).
Proof.
 intros K J G E. destruct (up_any k j st K J G E) as (_ & Rs & R & Nv).
 exact (conj R (conj Rs (Nv b f))).
Qed.

Definition CleanT k len (sts:nat->xstate) :=
 forall i,i<len -> xFact k i (sts i).

(* Both heads read one slot per row. The cost of each slot plus
   the credit of its successor fits in the current credit. The same
   induction therefore supplies the run and its total width. *)
Local Notation credit := lin3xz1_grow.credit.
Theorem read_stack k sts c : 6<=k -> forall len j b f,
 j+len+4<=k -> CleanT k (j+len) sts -> allowed k j b f ->
 let P:=dP (rD k j) in exists g out,g+credit k (j+len)<=credit k j /\
 lin3xv4_link.stackRead P c b len g f out (xrowsB k j b sts len).
Proof.
 intro K. induction len as [|len IH];intros j b f J G A P.
 - exists 0,f. rewrite Nat.add_0_r. split;[lia|].
   exact (stack_empty _ _ _ _).
 - replace (j+S len) with (S j+len) in * by lia.
   pose proof (G j ltac:(lia)) as F.
   destruct (IH (S j) _ _ ltac:(lia) G (next_allowed k j _ b f K ltac:(lia) F))
     as (g & out & B & Tail).
   set (h:=readHeight k j c b). exists (h+g),out. split.
   { pose proof (lin3xz1_grow.read_budget k j c b K ltac:(lia)). unfold h. lia. }
   rewrite (lin3xu0_row.row_next_size k j K ltac:(lia)) in Tail. fold P in Tail.
   destruct (bounds _ _ _ F) as (_ & _ & Big). fold P in Big.
   exact (stack_cons P c b _ len h g _ f _ out _ _ ltac:(lia) (read_row _ _ _ F c b f A) Tail).
Qed.
Lemma ready k len sts : len+4=k -> CleanT k len sts -> lin3xz1_pass.Ready k sts.
Proof.
 intros L G j J I. pose proof (G j ltac:(lia)) as F. split;[exact F|].
 intro E. destruct (up_any k j _ ltac:(lia) I F E) as (B & _ & R & _).
 exact (conj B R).
Qed.

Section Cover.
Variables (n0 i:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation T := (dP (lin3e584_row.profile k i)).
Hypothesis Ki : k=i+6.
Lemma K : 6<=k. Proof. clear - Ki. lia. Qed.
(* The same family supplies both forward and return walks. *)
Theorem states : exists sts,CleanT k (2+i) sts.
Proof.
 pose proof K as Ge.
 assert (C2:24<=C).
 { destruct i as [|z].
   - change (k=6) in Ki. rewrite Ki,(proj1 lin3zh4_num.root6). lia.
   - exact (lin3xv6_cover.c24 n0 z ltac:(lia)). }
 assert (All:forall len,len+4<=k -> exists sts,forall j,j<len -> xFact k j (sts j)).
 { induction len as [|len IH];intro Ln;[exists (original k);intros j I;lia|].
   destruct (IH ltac:(lia)) as (sts & G).
   destruct (row_stateC k len Ge ltac:(lia) C2) as (st & F). exists (fun j=>if j=?len then st else sts j).
   intros j I. destruct (Nat.eqb_spec j len) as [->|Ne];[exact F|apply G;lia]. }
 exact (All (2+i) ltac:(lia)).
Qed.
Section States.
Variable sts : nat->xstate.
Hypothesis G : CleanT k (2+i) sts.

(* At depth zero the top calls row three immediately. *)
Theorem before_two w R c :
 lin3e636_base.clockState n (lin3e763_chain.leaders k i) T (lin3e570_row.rowIn (lin3e584_row.profile k i) (lin3e584_plan.amount k i)) R 10 w c ->
 exists dst,c -[tm]->* dst /\ lin3e729_inner.beforeTwo n (xrowsB k 1 false sts (1+i) (runsZ T w R)) dst.
Proof.
 intro Start.
 exact (lin3xz1_pass.pass_all n i sts _ c Ki (ready k (2+i) sts ltac:(lia) G)
   (lin3e666_tail.clock_flexible _ _ _ _ R 10 w c _ [] Start eq_refl)).
Qed.
(* The visible marker is the last turn's marker. If the replacement
   itself lands at the deadline, missing the toll forces the same count. *)
Lemma root_rear st T : xFact k 0 st ->
 lin3e716_fields.secondRear k C (xrowB k 0 false st T).
Proof.
 intro Fact. pose proof K as Ge.
 set (d:=rD k 0). set (r:=lin3xu0_row.rR k 0). set (u:=rU k 0).
 set (m:=lin3e668_law.finalCall C).
 assert (L:u<=m) by exact (lin3v18_second.horizon_final k Ge).
 pose proof (proj1 (lin3xu0_row.row_plain k 0 Ge ltac:(lia))) as V.
 destruct (lin3e664_prefix.usable d r m V) as (Bound & Fit & _).
 split;[exact Fit|].
 change (xrowB k 0 false st T) with
   (lin3e766_roll.afterPasses d r (firstDate st) (u/2) (S m) (savedSlot st T)).
 unfold lin3e766_roll.afterPasses.
 assert (E:lin3e716_iter.savedCount d r (firstDate st) (u/2) (S m-firstDate st)=
   lin3e659_bound.wideMarker d r m).
 { destruct (S m-firstDate st) as [|t] eqn:Dt.
   - destruct (shape _ _ _ Fact) as [->|(_ & Low & A)].
     + change (firstDate (original k 0)) with u in Dt. lia.
     + fold u in A. assert (Um:u=m) by lia.
       change (lin3e570_row.rowPrice d r u<lin3e227_upper.tollL (dP d))%Z in Low.
       rewrite Um in Low|-*. cbn [lin3e716_iter.savedCount].
       pose proof (lin3xu0_row.row_rapid k 0 Ge ltac:(lia)) as Rp.
       destruct (lt_dec (lin3e659_bound.wideMarker d r m) (m/2)) as [Lt|N];[|lia].
       pose proof (proj1 (lin3e695_edge.first_iff d r m V Rp) (or_introl Lt)). lia.
   - cbn [lin3e716_iter.savedCount]. f_equal. lia. }
 rewrite E. eexists. reflexivity.
Qed.
Theorem enter_root X mid : lin3e729_inner.beforeTwo n (xrowsB k 1 false sts (1+i) X) mid ->
 exists root,mid -[tm]->+ root /\ lin3e787_seed.atRootB n (xrowsB k 0 false sts (2+i) X) root.
Proof.
 intros (z & Start & Row). pose proof K as Ge.
 pose proof (G 0 ltac:(lia)) as G0.
 assert (Nx:lin3xz1_pass.nextOK k 1 (xCarry (sts 0)) sts (1+i)).
 { intro E. destruct (up_any k 0 _ Ge ltac:(lia) G0 E) as (_ & _ & R & _).
   split;[lia|exact (more _ _ _ (G 1 ltac:(lia)) R)]. }
 destruct (lin3e786_clock.end_pass n C _ (xrowsB k 0 false sts (2+i) X) z mid Ge
   (lin3e671_law.root_date k (lin3r_rules.le_4_6 _ Ge)) Start
   (fun A Fl Wk Begin=>lin3xz1_pass.pass_x k 0 A mid z X sts (1+i)
     Fl Wk Row Nx G0 Begin)) as (dst & Run & At).
 exists dst. exact (conj Run (conj At (conj (root_rear _ _ G0) Logic.I))).
Qed.
Theorem clean_rowsX b f : allowed k 0 b f -> lin3xv4_prod.rowsAt n0 i f (xrowsB k 0 b sts (2+i)).
Proof.
 intro Rw. destruct (read_stack k sts true K (2+i) 0 b f ltac:(lia) G Rw) as (g & out & B & W).
 exists g,out,b. exact (conj (lin3xz1_grow.grow_all n0 i g Ki B) W).
Qed.
Lemma root_before : rU k 0<rM k 0.
Proof.
 change (rM k 0) with (S (lin3e668_law.finalCall C)).
 exact (proj2 (Nat.lt_succ_r _ _) (lin3v18_second.horizon_final k K)).
Qed.
(* The extra visit demanded by the root is the ordinary deadline visit. *)
Theorem againX X : lin3ya6_three.again k (xrowsB k 0 false sts (2+i) X) (xrowsB k 0 true sts (2+i) X).
Proof.
 eexists. eexists. split;[exact (more _ _ _ (G 0 ltac:(lia)) (or_introl root_before) _)|reflexivity].
Qed.

(* A single visit law serves the two return registers. It also records
   whether the root walked through the first row a second time. *)
Lemma root_walk x mg : x<=1 -> lin3f10_guard.rOK mg -> lin3f10_guard.rOK (mg+1) ->
 exists R b,lin3ya6_proot.reading k x mg R b /\ allowed k 0 b (lin3xt2_prod.gF R) /\
 forall X c,lin3e787_seed.atRootB n (xrowsB k 0 false sts (2+i) X) c ->
 exists dst,c -[tm]->+ dst /\ lin3xs4_stop.siteR n (lin3xt2_prod.rearG n0 R (xrowsB k 0 b sts (2+i) X)) dst.
Proof.
 intros X1 R0 R1.
 destruct (lin3ya6_proot.root_cases n0 K x mg X1 R0 R1) as (R & b & Read & Law).
 exists R,b. split;[exact Read|]. destruct b.
 - destruct Law as (Ef & Rs & L). split.
   + rewrite Ef. intros _. split;[left;exact root_before|split;[exact Rs|discriminate]].
   + intros X c At. exact (L _ _ c (againX X) At).
 - split;[discriminate|]. exact (fun X=>Law _).
Qed.
End States.

Theorem step_cover mm : (64<=lin3e83_law.pK k)%Z -> lin3xs4_stop.stopAt n i mm ->
 forall src:Q*tape,lin3v05_end.entAt n i src ->
 exists dst,src -[tm]->+ dst /\ lin3v05_end.entW n i dst.
Proof.
 intros P64 St src (ic & ice & u & gd & A).
 destruct states as (sts & Cl).
 destruct lin3xv7_root.rok_nine as (G0 & G1).
 destruct (root_walk sts Cl 1 9 (le_n 1) G0 G1) as (R & b & Rd & Rx & L).
 pose proof (lin3ya6_proot.ordinary n0 K R b Rd) as Wk.
 destruct (lin3f49_tail.history_v (ic:=ic) n ice u gd _ i src Ki A) as (c & Y & w & R0 & Clock & Full & Tail).
 destruct (before_two sts Cl w Y c Clock) as (mid & R1 & Bt).
 destruct (enter_root sts Cl _ mid Bt) as (root & R2 & At).
 destruct (L _ root At) as (site & R3 & Site).
 destruct (lin3xv4_prod.to_contact n0 i mm R _ Ki P64 St Wk (clean_rowsX sts Cl b _ Rx) site _ Site)
   as (M & fl & q' & e & R4 & Qb & Cap & End).
 pose proof (progress_evstep_trans _ _ _ _ R0 R1) as ToTwo.
 pose proof (progress_trans _ _ _ _ ToTwo (progress_trans _ _ _ _ R2 (progress_trans _ _ _ _ R3 R4))) as Run.
 destruct (lin3xs4_parts.finish_contact n i w Y M q' fl e Ki Full Tail Qb Cap End) as (dst & Go & N).
 exists dst. exact (conj (progress_trans _ _ _ _ Run Go) N).
Qed.
End Cover.
End lin3ze1_cover.

Module lin3ya4_list1.
(* The child uses the whole stack starting at the first saved row.
   An extra visit has already been charged by read_stack. *)
Import lin3r_rules lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e584_row lin3e699_guard lin3f10_guard lin3f27_link lin3f49_tail
 lin3f59_rows lin3xz1_state.
Section Prod.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Variable sts : nat->xstate.
Hypothesis Cl : lin3ze1_cover.CleanT k (3+z) sts.
Theorem pass_C : lin3xv4_entry.PassL n0 z (xrowsB k 1 false sts (2+z)).
Proof.
 intros R c Start. exact (lin3xz1_pass.pass_all n (S z) sts R c ltac:(lia)
   (lin3ze1_cover.ready k (3+z) sts ltac:(lia) Cl) Start).
Qed.

Theorem rows_C hh b fr : 2*hh<=8*lastTurn k+42 -> allowed k 0 b fr ->
 lin3xy6_step.RowsB n z hh b fr (xrowsB k 0 b sts (3+z)).
Proof.
 intros Hh Allow. set (D:=dP (profile k (S z))).
 pose proof (lin3v19_floor.base_floor n z hh Kz Hh) as Floor. cbv zeta in Floor. fold D in Floor.
 destruct (lin3v05_band.top_facts k z Kz) as (_ & HT & _ & _ & Hz & FL & _).
 cbv zeta in HT,FL. fold D in HT.
 assert (EP:P=8*P0K k+16) by (unfold upperP,Pnx,PK;lia).
 pose proof (lin3v05_step.limit_top k (S z) ltac:(lia)) as LT.
 fold D in LT. change (Pnx (PK k)) with P in LT.
 pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as L2.
 pose proof (limit_mono P D ltac:(lia)) as LD.
 pose proof (limit_mono D (Pnx D) ltac:(unfold Pnx;lia)) as LC.
 destruct (lin3ze1_cover.read_stack k sts false ltac:(lia) (2+S z) 0 b fr ltac:(lia) Cl Allow)
   as (growth & fo & Fits & Walk).
 pose proof (lin3xz1_grow.grow_all n0 (S z) growth ltac:(lia) Fits) as G. fold D in G.
 change (dP (lin3xu0_row.rD k 0)) with (Pnx P) in Walk.
 unfold lin3xv4_link.stackRead in Walk. rewrite lin3i48_shape.lift_contact in Walk. fold D in Walk.
 intros q s Lo Hi At. fold D in Hi.
 destruct (Walk 21%Z q s ltac:(lia)
   ltac:(clear -Lo Floor HT Hz EP;destruct b;unfold Pnx in Lo;lia)
   ltac:(clear -Hi G LT L2 HT;lia) At) as (o & l & e & y & Run & Out & Y & Map).
 exists o,l,e,y,(21+Z.of_nat (2+S z))%Z,fo.
 split;[exact Run|]. split;[exact Out|]. split.
 { fold D. change (q+(if b then Pnx P+2 else 0)<=y<=q+growth) in Y. clear -Lo Hi G Y. lia. }
 split;[exact Map|].
 intros w Ex.
 destruct (profile_basic k (S z) 0 ltac:(lia) ltac:(lia)) as (RA & A0 & _).
 pose proof (lin3e288_class.max_width _ (proj1 (proj1 A0))) as M.
 unfold tenFull in Ex. cbv zeta in Ex. destruct Ex as (s0 & p & v & St & Band & Ten & Exa & LP).
 split;[eexists;exact (lin3i13_top.top_pin _ _ s0 p v w RA A0 M St Band Ten Exa LP)|].
 fold D. unfold rOK. clear -Floor HT Hz FL LT LD LC.
 destruct fo;cbv zeta;unfold Pnx in LC|-*;lia.
Qed.

Definition Step : Prop := forall src:Q*tape,lin3v05_end.entW n0 z src -> lin3xs4_kid.lineStep n z src.
Hypothesis K4 : k mod 4=0.
Lemma step_C hh TD b fr : 2*hh<=8*lastTurn k+42 -> allowed k 0 b fr ->
 lin3xy6_step.CrossB n TD (xrowsB k 1 false sts (2+z)) (xrowsB k 0 b sts (3+z)) ->
 lin3w37_chain.childHeadX n z TD hh b fr -> Step.
Proof.
 intros Hh Rs Cr Head src Nx.
 exact (lin3xy6_step.step_B n0 z TD hh b fr _ _ src Kz K4 Hh Cr Head (rows_C hh b fr Hh Rs) pass_C Nx).
Qed.
End Prod.
End lin3ya4_list1.

Module lin3zg_head.
(* Read the root. The child will then walk the entire stack. *)
Import lin3b2_rle lin3e20_zone lin3e35_kap lin3e41_tow lin3e221_loop lin3e223_place lin3e671_law lin3e699_guard lin3e714_train.
Local Opaque rootDate.
Definition overT k u mr (B:list run->list run) (TD:lin3x48_gstop.tdT) : list run->nat->nat->nat->N->list run->Prop :=
 fun U => TD (lin3ya4_rear0.rearOf k u mr (B U)).
Section Head.
Variables (n0 z:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation C := (rootDate k).
Local Notation P := (upperP k).
Hypothesis Kz : k=z+7.
Theorem head_after_root u mr (b:bool) B f (TD:lin3x48_gstop.tdT) hh cb :
 lin3ya6_proot.reading k 0 19 (lin3xt2_prod.mkG u mr B f) b ->
 33<=cb<=4*PK k+9 ->
 (forall i m,lin3ya4_rear0.RootSweep k i m -> lin3ya4_rear0.RearRead n TD i m hh cb) ->
 C+4<=lastTurn k -> 8*lastTurn k+36<=2*hh ->
 lin3w37_chain.childHeadX n z (overT k u mr B TD) hh b f.
Proof.
 intros (Hm & Ready & lo & gr & Ul & Wy & Bot) C0 Stop Cq3 Hh.
 cbn [lin3xt2_prod.gH lin3xt2_prod.gU lin3xt2_prod.gB lin3xt2_prod.gF] in Hm,Ready,Ul,Bot.
 pose proof (proj2 (lin3f18_sweep.root_before k ltac:(lia))) as Bound.
 assert (Sw:lin3ya4_rear0.RootSweep k u mr) by (split;[lia|split;[lia|split;[lia|exact Ready]]]).
 pose proof (Stop u mr Sw) as Pass.
 unfold lin3w37_chain.childHeadX,overT. cbv zeta. set (q:=lastTurn k) in *. intros U h a t g R Fb Td Pay.
 destruct (Pass _ h a t g R Fb Td Pay) as (e & y & obj & len & Run & Rw & Low & Up & I).
 fold q in Run,Rw,Low,Up,I. set (ut:=lin3e705_end.turnsLeft (S n) hh) in *.
 assert (ES:S (q-C)*(P+3)=S (q-u)*(P+3)+lo) by (destruct Ul as [(-> & ->)|(-> & ->)];[lia|replace (S (q-C)) with (S (S (q-S C))) by (clear -Cq3;lia);ring]).
 assert (EP:P=4*PK k+8) by (unfold lin3e223_place.upperP,Pnx;lia). assert (EK:PK k=2*P0K k+2) by (unfold PK;lia).
 assert (E4:4*(P+3)<=S (q-u)*(P+3)) by (apply Nat.mul_le_mono_r;clear -Ul Cq3;lia).
 assert (Y4:Pnx P+37<=y) by (clear -Low E4 C0;unfold Pnx;lia).
 set (D:=dP (lin3e584_row.profile k (S z))).
 pose proof (lin3x04_size.base_cap36 n z hh Kz Hh) as Cap.
 cbv zeta in Cap. unfold lin3v19_hbot.baseH in Cap. cbv zeta in Cap. fold q ut D in Cap.
 destruct (lin3v05_band.top_facts k z Kz) as (_ & HT & _). cbv zeta in HT. fold D in HT.
 pose proof (lin3v05_step.limit_top k (S z) ltac:(lia)) as L. fold D in L.
 change (Pnx (PK k)) with P in L.
 assert (Yhi:y+8*P+40<=limit P) by (clear -Up ES EP EK C0 Cap HT L;lia).
 destruct (Bot y e ltac:(lia) ltac:(lia) Rw) as (o2 & l2 & e2 & Path & Mg & I2).
 exists e2,(y+gr),(fun zz:side=>obj (o2 zz)),(len+l2).
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|].
 split.
 { unfold lin3f27_link.frontAt.
   replace (lin3f27_link.fH f) with (lin3xu3_core.digit f 0) by (destruct f;reflexivity).
   exact (lin3i06_rear.margin_mono 20 21 _ _ _ _ _ _ ltac:(lia) (lin3f27_link.p4_nonneg _) Mg). }
 split.
 - unfold lin3v19_hbot.baseH. cbv zeta. fold q ut.
   assert (L0:lo<=P+3) by (clear -Ul;lia).
   destruct b;unfold Pnx;clear -Low ES Wy L0;lia.
 - split;[destruct b;clear -Wy Up ES EP EK C0 Cap HT;lia|].
   rewrite I,(I2 U). reflexivity.
Qed.
End Head.
End lin3zg_head.

Module lin3ya4_cover14.
(* The child uses the common root walk. Its stop supplies the next return register. *)
Import lin3r_rules lin3e221_loop.
Section Kid.
Variables n0 z:nat.
Local Notation n := (S n0).
Local Notation k := (level n).
Hypothesis Kz : k=z+7.
Hypothesis K4 : k mod 4=0.
Theorem step_child : lin3ya4_list1.Step n0 z.
Proof.
 assert (Ki:k=1+z+6) by lia.
 destruct (lin3ze1_cover.states n0 (1+z) Ki) as (sts & Ct).
 destruct (lin3ya4_prod.sizes_k n z Kz) as (_ & _ & Cq & _).
 destruct (lin3ya5_stops.rear_stop n z Kz K4 (lin3ya1_gaps.scale64 k ltac:(lia)))
   as (hh & cb & Sz & TD & Law & Stop).
 destruct (lin3ze1_cover.root_walk n0 (1+z) Ki sts Ct 0 19 ltac:(lia)
   ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia))
   as ([u m B f] & b & Read & Allow & Go).
 refine (lin3ya4_list1.step_C n0 z Kz sts Ct K4 hh
   (lin3zg_head.overT k u m B TD) b f (proj2 (proj2 Sz)) Allow _ _).
 - intros X mid Bt.
   destruct (lin3ze1_cover.enter_root n0 (1+z) Ki sts Ct X mid Bt) as (root & R1 & At).
   destruct (Go X root At) as (edge & R2 & Site). destruct (Law _ edge Site) as (dst & R3 & End).
   exists dst. exact (conj (progress_trans _ _ _ _ (progress_trans _ _ _ _ R1 R2) R3) End).
 - exact (lin3zg_head.head_after_root n0 z Kz u m b B f TD hh cb
     Read (proj1 Sz) Stop Cq (proj1 (proj2 Sz))).
Qed.
End Kid.
Theorem child_target : forall k,8<=k -> k mod 4=0 -> lin3ex1_levels.stepAt k.
Proof.
 intros k K K4. assert (E:level (S (k-5))=k) by (unfold level;lia).
 apply (lin3ya1_cond.kid_stepAt k K K4).
 intros src _ En. exact (step_child (k-5) (k-7) ltac:(rewrite E;lia)
   ltac:(rewrite E;exact K4) src En).
Qed.
End lin3ya4_cover14.

Module lin3ze1_level.
(* Every pinch and fold level steps. The stop depends on the root.
   The rows use the same classification and descent as the child. *)
Import lin3r_rules lin3e221_loop lin3ze1_cover lin3ex1_levels.
Local Notation kk n0 := (level (S n0)).
Theorem reg_stop n0 i : kk n0=i+6 -> kk n0 mod 4=2 \/ kk n0 mod 4=3 ->
 (64<=lin3e83_law.pK (kk n0))%Z -> exists mm,lin3xs4_stop.stopAt (S n0) i mm.
Proof.
 intros Ki M P64. destruct i as [|z].
 - pose proof (proj2 lin3zh4_num.turn6) as F. change (kk n0=6) in Ki. rewrite <-Ki in F.
   destruct (lin3xs4_stop.stop_one n0 0 Ki P64 M (or_intror (or_intror (proj1 F)))) as (a & fr & qe & h & L & Sz).
   exists (S (lin3e699_guard.lastTurn (kk n0))),a,fr,qe,h. split;[left;exact (conj eq_refl L)|exact Sz].
 - destruct (lin3ya5_stops.reg_stop n0 z ltac:(lia) (Nat.le_0_l z) P64 M) as [H|H];eexists;exact H.
Qed.
Theorem level_wide n0 i : kk n0=i+6 -> kk n0 mod 4=2 \/ kk n0 mod 4=3 ->
 forall src:Q*tape,lin3v05_end.entAt (S n0) i src ->
 exists dst,src -[tm]->+ dst /\ lin3v05_end.entW (S n0) i dst.
Proof.
 intros Ki Rg. assert (Ge:6<=kk n0) by lia.
 pose proof (lin3ya1_gaps.scale64 (kk n0) Ge) as P64.
 destruct (reg_stop n0 i Ki Rg P64) as (mm & St).
 exact (step_cover n0 i Ki mm P64 St).
Qed.
Theorem reg_step k : 6<=k -> k mod 4=2 \/ k mod 4=3 -> stepAt k.
Proof.
 intros K M. assert (E:kk (k-5)=k) by (unfold level;lia).
 pose proof (level_wide (k-5) (k-6) ltac:(rewrite E;lia) ltac:(rewrite E;exact M)) as H.
 assert (E6:exists j,k=6+j) by (exists (k-6);lia). destruct E6 as (j & ->).
 unfold stepAt. destruct M as [M|M];rewrite M;intros c (Start & En);
 destruct (H c En) as (dst & R & N);exists dst;(split;[exact R|]);
 replace (6+j-6) with j in N by lia; exact (conj (progress_trans _ _ _ _ Start R) N).
Qed.
(* The six release statements include this restriction of reg_step. *)
Corollary reg_step10 k : 9<=k -> k mod 4=2 \/ k mod 4=3 -> stepAt k.
Proof. intros K. apply reg_step. lia. Qed.
End lin3ze1_level.
