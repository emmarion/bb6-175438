(* The start of a line opens its first pair and returns across the rear trains. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require line_gap line_start_register opening_root pair_turn.
From L3 Require Import child_enter frozen_word level_wake margin_law merge_token row_visit size_regular size_row token_balance visit_contact.
Import ListNotations.

Module line_opening_pair.
Import row_visit margin_law machine_rules sweep_tape reading_table merge_token register_state train_step sweep_round register_end row_gaps
 line_descent.
Local Open Scope nat_scope.
(* A register in the lower half of its range reads two trains that end in Wide. The first end gives it a head digit zero,
   the second one takes it away again, and without a head it returns in the gap. *)
Theorem return_pair r q p t b s B g l X h R c : let z:=t+S (p+q) in
 1<=r<=5 -> 5<=t -> 1<=p<=S t -> (6<=Z.of_nat g<=64*p4 t)%Z ->
 margin (Z.of_nat r) (p4 t) KE 0 q b s -> lower s -> slack z h ->
 holding s B (ls l (btoks [X])) (train Wide p g (train Wide t h R)) c ->
 exists u G, (3*p4 z<=Z.of_N u<=Z.of_nat (massO p B g+register_cells.trainMass t)+33*p4 z /\ Z.of_nat h-40*p4 z<=Z.of_nat G<=Z.of_nat h)%Z /\
 c -[tm]->+ walkS l [X] (u+2) (frozen0 z G R).
Proof.
 rewrite (Nat.add_comm p q). intros z Rr T5 Pp Gg M L A H. unfold slack in A.
 pose proof (compare_p4 5 t T5) as Big. change (p4 5) with 1024%Z in Big. pose proof (compare_p4 (S t) z ltac:(lia)) as Tz. rewrite fourS in Tz.
 destruct (train_step (Z.of_nat r) t KE 0 q b s p Wide g _ _ _ _ ltac:(clear - Rr;lia) ltac:(clear - Big;lia) ltac:(discriminate) ltac:(clear - Pp;lia) M Gg eq_refl) as (s1 & T1 & M1 & L1).
 destruct (pass_word _ _ _ _ _ _ (train Wide t h R) _ T1 H) as (c1 & R1 & H1).
 assert (E:z=S (q+p)+t) by (unfold z;clear;lia). set (w:=S (S z)).
 assert (Pw:p4 w=(16*p4 z)%Z) by (unfold w;rewrite !fourS;clear;lia).
 destruct (train_return (Z.of_nat r) t KE 1 (S (q+p)) _ s1 t Wide KE w _ (ls l (btoks [X])) h R c1 ltac:(clear - Rr;lia) ltac:(clear - Big;lia) ltac:(discriminate) ltac:(clear - T5;lia)
   M1 (L1 L) ltac:(intro;rewrite <-E;reflexivity)
   ltac:(rewrite Pw;clear - A Tz Big;lia) H1) as (V & y & G & (Low & Up & _) & End & Gap & Count).
 rewrite Pw in Low,Up. pose proof (visit_landing.Tthr_range w) as Cw.
 cbn [endNeed endGap register_cells.tofs length] in Gap,Count. change (length (cells Wide)) with 10 in Count.
 assert (F:(16*p4 z<=5*V)%Z) by (clear - Low Rr Tz Big;nia).
 pose proof (row_constants.p4_lin z ltac:(clear - E T5;lia)) as Lin.
 assert (Yb:(3*p4 z+3<=Z.of_nat y<=Z.of_nat (massO p B g+register_cells.trainMass t)+33*p4 z)%Z) by (unfold massO;clear - Count F Up Tz Big Lin;unfold w in *;lia).
 exists (N.of_nat y),G. split;[split;[clear - Yb;lia|clear - Gap Up Cw Tz Big F Lin;unfold w in *;lia]|].
 eapply evstep_progress_trans;[exact R1|]. rewrite (walkS_chr _ _ _ _ y) by (clear - Yb Tz Big;lia). rewrite <-row_visit.ready_zeros in End. cbn [endTail length leftBy freeze_tape isV kT tc] in End. replace (S (S (w-2))) with w in End by (unfold w;clear;lia).
 rewrite <-frozen_block.wov_fzB in End by (unfold w;clear;lia). replace (S (w-1)) with w in End by (unfold w;clear;lia). exact End.
Qed.
End line_opening_pair.

Module line_opening.
Import line_opening_pair pair_start size_costs machine_rules contact_child_words merge_token list_read pair_first frozen_open line_descent
 level_number pair_turn child_enter row_visit size_level row_gaps register_state sweep_tape train_left frozen_word line_start_register turn_paid
 token_balance pair_place level_death register_end margin_law.
Local Open Scope nat_scope.
(* A line starts in front of a frozen register. The first register takes its gap in, wakes the word and dies behind it, and its parent
   leaves more than the next register can read, so that one dies in front of two trains. The first pair closes and sends a register
   over both: it takes back their width z and freezes in the gap G. *)
Theorem prepare n gd g r : let ka:=S (S n)+2 in let z:=line_descent.depth n in
 level_wake.last_gap n gd -> line_descent.ample z g ->
 exists m G,(3*p4 z<=Z.of_N m<=110*p4 z /\ Z.of_nat g-64*p4 z<=Z.of_nat G<=Z.of_nat g)%Z /\
 DthAt (S n) true gd (at_B n g r) -[tm]->+ pair_placed.returned ka 7 0 (leftFrom ka 9 (Lres (S n))) m (frozen0 z G r).
Proof.
 intros ka z D Room. assert (K:3<=ka) by (unfold ka;lia). set (t:=sizeV (t0 n)) in *. set (p0:=P0K ka). set (p:=countT ka). set (q:=sizeM ka).
 destruct (line_descent.sizes n) as (T20 & Wd & Older & _). fold ka p0 in Wd. fold ka in Older. assert (Old:S (p+q)=2*t+4) by (change (S (p+q)=14*t0 n+38) in Older;unfold t,sizeV;lia). clear Older. pose proof (compare_p4 t z (Nat.le_add_r _ _)) as Cost. pose proof (four_pos t) as Zt.
 pose proof (compare_p4 (5+p0) t ltac:(unfold wide,t,sizeV in *;lia)) as C. rewrite p4plus in C. change (p4 5) with 1024%Z in C. pose proof (four_pos p0) as Zp.
 unfold line_descent.ample in Room.
 (* the falls *)
 destruct (parent_falls (S n) true) as (s & B & (M & L) & (_ & Bs) & Run). fold ka p0 in M,Bs,Run.
 destruct (Run gd (at_B n g r) (fun y T=>exists h,(Z.of_nat g-24*p4 t<=Z.of_nat h<=Z.of_nat g /\ p4 (S t)<=Z.of_nat y<=3*p4 (S t))%Z /\ T=train Wide t h r))
   as (y & T & b & s2 & B2 & c0 & (h & (Hg & Y1 & Y2) & ->) & (Hb & _) & Op & Start & Held).
 { intros l e Hold. destruct (irregular_run n gd g (p4 (p0-3)) s B l r e D ltac:(pose proof (four_pos (p0-3));lia) M L Bs ltac:(unfold line_descent.ample;fold t;clear - Room Cost;lia) Hold) as (h & y & Hg & Y & Die).
   exists y,(train Wide t h r). split;[exists h;exact (conj (conj Hg Y) eq_refl)|]. split;[fold t in Y;rewrite fourS in *;clear - Y C Zp;lia|exact Die]. }
 clear Run M L Bs. rewrite fourS in Hb,Y1,Y2.
 destruct (bounded_drop ka b s2 B2 (leftFrom ka 5 (Lres (S n))) (train Wide t h r) c0 K) as (v & a & (Lo & Hi) & (A1 & A2) & Fall);[|exact Op|exact Held|].
 { pose proof (compare_p4 (tsize p0+3) t ltac:(unfold tsize,t,sizeV,wide in *;lia)) as E. fold p0. unfold power. clear - E Hb Y1 C Zp Zt. lia. }
 change (tsize (P0K ka)) with p in Lo,Hi,A1,Fall.
 (* the pair *)
 assert (Sizes:10<=p /\ p+3<=q<=3*p /\ PK ka+3<=p /\ PK ka+3<=q) by (pose proof (PZ ka);pose proof (lZ ka K);unfold p,q,countT,tsize,sizeM,PEof,PK;lia).
 assert (T4:t+4<=q) by (unfold t,q,sizeV,sizeM,PEof,PK,p0 in *;lia).
 pose proof (compare_p4 (S (S (S p))) q ltac:(lia)) as Sep. rewrite !fourS in Sep. pose proof (four_pos p) as Pp.
 pose proof (compare_p4 (S (S (S (PK ka)))) p ltac:(lia)) as Tk. rewrite !fourS in Tk. rewrite fourS in Lo,Hi.
 pose proof (compare_p4 6 (PK ka) ltac:(pose proof (PZ ka);unfold PK;lia)) as Large. change (p4 6) with 4096%Z in Large.
 destruct (first_placement (S n) 5 v ltac:(fold ka;lia) ltac:(fold ka;clear - Tk Lo;lia)) as (w & Ceil & (Lw & _) & Path). fold ka in Lw,Path.
 pose proof (pair_place.early_index ka 7 0 K ltac:(unfold expOK;lia) ltac:(lia)) as Test.
 pose proof (child_of_merge.paid_band ka 7 2 K (proj1 Test) (proj2 Test)) as Band.
 pose proof (rem_nonneg ka 7 2 K ltac:(unfold expOK;lia)) as R0. assert (R1:(4*remT ka 7 2<=p4 (PK ka))%Z) by lia.
 set (g1:=N.to_nat w). set (l:=leftFrom ka 9 (Lres (S n))). set (R:=train Wide p a (train Wide t h r)).
 pose proof (p4_eq (PK ka)) as Pe.
 destruct (pair_three.merge_placed ka 5 0 w l R K (list_read.early_fits ka (5+4) K ltac:(lia)) ltac:(lia)
   (pair_place.paid_full _ _ _ Test)) as (Con & Mg & Close).
 set (X:=Z.to_N (token_formula.tok1 ka 7)).
 destruct (merge_token.merged_holds (PK ka) _ Con g1 (ls l (btoks [X])) R (size_row.regA_PL ka 0 K) R0 R1 Mg
  ltac:(pose proof (row_constants.p4_lin (PK ka) ltac:(unfold PK,P0K;lia));unfold PEof;lia) ltac:(unfold q,sizeM in *;lia)) as (c & Step & d & M & (Bounds & Mb) & Reg).
 change (p4 q<=2*d<3*p4 q)%Z in Bounds. change (Z.of_nat M<=256*p4 q)%Z in Mb.
 destruct (return_pair 5 q p t _ _ M a l X h r _ ltac:(clear;lia) ltac:(unfold t,sizeV;clear;lia) ltac:(clear - Old T4 Sizes;lia)
   ltac:(split;[clear - Tk Large A1;lia|clear - A2 Hb Y2;lia])
   (visit_contact.loose_margin q t d ltac:(unfold t,sizeV;clear;lia) T4 Bounds) ltac:(unfold lower;clear - Bounds;lia)
   ltac:(unfold slack;change (t+S (p+q)) with z;clear - Room Hg Cost;lia) Reg) as (u1 & G & ((U & V) & Gap) & Finish). change (t+S (p+q)) with z in U,V,Gap,Finish.
 exists u1,G. split;[split;[split;[exact U|]|clear - Gap Hg Cost;lia]|].
 - assert (Ez:z=t+S (p+q)) by reflexivity.
   pose proof (compare_p4 (S q) z ltac:(lia)) as Cq. rewrite fourS in Cq. pose proof (compare_p4 (S (S (S t))) z ltac:(lia)) as Tz. rewrite !fourS in Tz.
   pose proof (register_cells.mass_formula p). pose proof (register_cells.mass_formula t). pose proof (row_constants.p4_lin z ltac:(lia)) as Lin.
   pose proof (compare_p4 p z ltac:(lia)). unfold merge_token.massO in V. clearbody z. lia.
 - eapply progress_trans;[exact (progress_evstep_trans _ _ _ _ Start Fall)|]. eapply progress_trans;[apply Path|]. rewrite (left_pair ka (5+2) _ K) by (apply list_read.early_fits;lia).
   exact (progress_trans _ _ _ _ (progress_evstep_trans _ _ _ _ Close Step) Finish).
Qed.
(* A level that starts with a gap which its death uses up, then a frozen register, then the gap G in front of a word R. G pays for
   every visit up to the height i. The root meets the frozen word like that of a loose row. *)
Theorem first_register n i G R src : let e:=exitSize n in e+3<=i -> line_descent.ample i G -> line_gap.DeathGap n G R src ->
 exists c,src -[tm]->+ c /\ root_free.registerAt true n e i G R c.
Proof.
 intros e Le Big (gd & Eg & ->). rewrite line_gap.next_front. set (ka:=level n). set (z:=line_descent.depth n).
 pose proof (line_sizes n) as Sz. cbv zeta in Sz. fold ka z in Sz. assert (Deep:upperP ka+5<=z) by lia.
 assert (Ee:e=visit_loose_row.dbHeight (upperP ka) (S (S z))) by (unfold e,exitSize,trainExit,childP,visit_loose_row.dbHeight,pair_start.endHeight;rewrite <-high_eq;fold ka z;lia).
 assert (Space:visit_loose_row.spacing (upperP ka) (S (S z))).
 { unfold visit_loose_row.spacing. rewrite <-high_eq. clear - Sz. lia. }
 pose proof (compare_p4 z i ltac:(rewrite Ee in Le;unfold visit_loose_row.dbHeight,pair_start.endHeight in Le;lia)) as Re. pose proof (four_pos z).
 unfold line_descent.ample in Big.
 destruct (prepare n gd G R Eg ltac:(unfold line_descent.ample;fold z;lia)) as (m & f & ((M & Mup) & Gap) & Run).
 fold z in M,Mup,Gap,Run. change (S (S n)+2) with ka in Run.
 pose proof (register_size.compare_p4 2 z ltac:(unfold upperP,Pnx in Deep;lia)) as Few. change (p4 2) with 16%Z in Few.
 pose proof (compare_p4 z (S (S z)) ltac:(lia)).
 pose proof (compare_p4 _ _ Deep). destruct (opening_root.late_opening true n (N.to_nat m) (S (S z)) i G R (root_turn.behind true R false (S (S z)) f) ltac:(fold ka;lia) Space) as (dst & Late & Reg).
 { exists f. split;[lia|]. split;[|reflexivity]. unfold root_turn.creditAt,register_end.power. pose proof (four_pos (S (S z)+3)). lia. }
 fold ka in Reg. rewrite <-Ee in Reg. exists dst. split;[|exact Reg].
 refine (progress_trans _ _ _ _ Run _). rewrite pair_three.returned_ready. unfold root_turn.behind in Late. replace (S (S z)-2) with z in Late by lia. unfold frozen0. rewrite frozen_block.wov_fzB by lia. exact Late.
Qed.
End line_opening.
