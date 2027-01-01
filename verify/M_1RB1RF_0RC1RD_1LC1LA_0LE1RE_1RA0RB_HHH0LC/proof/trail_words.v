(* A register walks over the words that the turns have left in a trail, and one pass over all pairs that are left. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require landing_residue list_read machine_rules margin_range pair_first pair_three price_charge_at price_register register_residue
 register_state row_after_cut row_order row_toll size_costs size_level slot_two_words strip_head strip_search token_formula token_tests token_window
 trail_broad trail_end trail_turn pair_turn.
From L3 Require Import margin_law merge_token row_visit size_regular.
Import ListNotations.
Import size_regular trail_broad size_level row_after_cut token_formula trail_end machine_rules token_window pair_turn landing_residue trail_turn
 token_tests price_register list_read pair_first pair_three register_state register_residue margin_range margin_law slot_two_words row_visit.
Local Open Scope nat_scope.
(* What the turns leave is a list of the objects that a register reads (slot_two_words), and behind it the list l of the slot. `behind k any g z l`: a register that
   comes to the gap g, in front of l, can read both, if it has the size of the next row when it has walked over z more cells. So z counts the words in front of l. *)
Definition behind k any g z l := forall x,Pnx (PK k)<=regSize (PK k) (x+z) -> ranged (regSize (PK k) x) g /\ leads (PK k) (x+2) (near any (rN g)) enters l.
Lemma behind_follows k any g l : ranged (Pnx (PK k)) g -> follows (PK k) any (rN g) l -> behind k any g 0 l.
Proof. intros G F x S. rewrite Nat.add_0_r in S. split;[exact (ranged_up _ _ _ S G)|exact (F _ _ (size_next _ _ _ _ S))]. Qed.
(* A register never becomes smaller than P, so one more marker behind it keeps the law. *)
Lemma behind_mark k any g v z l : ranged (PK k) g -> (any=true -> 1<=rN g<=3) -> behind k false v z l -> behind k any g (S z) (slot_two_words.Mark v::l).
Proof.
 intros G R Next x S. destruct (Next (x+1) ltac:(rewrite <-Nat.add_assoc;exact S)) as (V & F). split;[exact (ranged_up _ _ _ (Nat.le_max_l _ _) G)|].
 apply mark_leads;[exact (near_valid _ _ R)|exact (ranged_up _ _ _ (size_up _ _ (x+1) (x+2) (le_n _) ltac:(lia)) V)|]. replace (x+2+1) with (x+1+2) by lia. exact F.
Qed.
Lemma behind_marks k z l gs : forall any g,Forall (ranged (PK k)) (g::gs) -> (any=true -> 1<=rN g<=3) ->
 (forall b e,ranged (PK k) e -> rN e=endRes (rN g) gs -> (b=true -> any=true /\ 1<=rN e<=3) -> behind k b e z l) -> behind k any g (length gs+z) (marksOf gs++l).
Proof.
 induction gs as [|a gs IH];intros any g G R Next;inversion G as [|? ? G1 G2];subst;[exact (Next _ _ G1 eq_refl (fun E=>conj E (R E)))|].
 refine (behind_mark _ _ _ _ _ _ G1 R (IH false a G2 ltac:(discriminate) (fun b e Ge Re B=>Next b e Ge Re _))). intro E. destruct (B E). discriminate.
Qed.
(* A head that is not full. With a=2^pK and U=4a-15Y the seed of its price is, up to a multiple of 128 a^3, a small multiple of a^3 and
   not zero. 128 a^3 is a power of four, for the size is a multiple of four. So the head lands by the law of a row (row_toll.aligned_drop). *)
Theorem price_drop k i j : 3<=k -> expOK i j -> (14<tokJ k i j<capK k)%Z -> row_order.dropAt (PK k) (remT k i j) (row_toll.fall (PK k) (remT k i j)).
Proof.
 intros K E (F & C). pose proof (p_big k K) as Pb.
 assert (Sc:(exists h,2*Z.of_nat h=3*pK k+3 /\ p4 h=8*(2^pK k*2^pK k*2^pK k))%Z).
 { destruct (proj1 (Nat.Lcm0.mod_divide _ _) (merge_token.pair_walk.scale_four k ltac:(lia))) as [z M]. unfold PK in M. exists (3*z).
   assert (H:(2*Z.of_nat (3*z)=3+(pK k+pK k+pK k))%Z) by (unfold pK;lia).
   split;[lia|]. rewrite !p4_eq,token_tests.pow4_2,H,!Z.pow_add_r by lia. reflexivity. }
 destruct Sc as (h & Hz & Sc). pose proof (size_costs.regP k K) as R. destruct (Price.token_tests k i j K E) as (C1 & F1 & _).
 destruct (Price.lean_room k i j K E ltac:(lia) ltac:(lia)) as (L & H). destruct (A_big k K) as (A & Pa).
 pose proof (KR_form k K) as Kr. pose proof (token_window.width k) as W. cbv zeta in Kr,W. pose proof (tok_div3 k i j) as D3. pose proof (rem_four k K i j E) as M4.
 pose proof (KR_UKg (PK k)) as Ku. pose proof (AP_UKg (PK k)) as Ap. pose proof (capK_L k) as Ca. rewrite Ca in C.
 assert (Pe:Z.of_nat (PK k)=(2*pK k+2)%Z) by (unfold PK,pK;lia). assert (Pz:Z.of_nat (P0K k)=pK k) by reflexivity.
 set (x:=remT k i j) in *. set (t:=tokJ k i j) in *. set (a:=(2^pK k)%Z) in *. set (U:=(4*a-15*Yq k i j)%Z) in *.
 assert (U1:(1<=U)%Z) by (unfold U;lia).
 assert (A3:(1048576*a<=a*a*a)%Z) by (clear - A;nia). assert (AU:(a*a*a<=a*a*a*U)%Z) by (clear - A3 A U1;nia).
 pose proof (register_size.L_A h) as Lh. rewrite Sc in Lh.
 destruct (row_toll.aligned_drop (PK k) h h x R ltac:(lia) ltac:(lia)) as (_ & Dr).
 - set (s:=strip_search.lowStart (PK k) x). assert (S3:(3*s=4*t-24-896*(a*a*a*a))%Z) by (unfold s,strip_search.lowStart,price_charge_at.chargeAt; lia).
   apply (strip_search.digits_of _ _ _ 3 (128*(a*a*a)-(512*(a*a*a*U)-4*t)-24)%Z);unfold strip_head.marginSize;rewrite ?register_size.fourS,?Sc.
   + reflexivity.
   + exists (4*U-7*a-1)%Z. clear - S3. lia.
   + clear - L H A3 A;lia.
   + clear - L H A3 A Pa Pe;lia.
   + unfold s,strip_search.lowStart,price_charge_at.chargeAt. clear - M4 Pe W. lia.
   + clear - A3 A Pa Pe;lia.
 - unfold startBand. lia.
 - change (price_register.tollL (PK k)) with (UKg (PK k)) in *. lia.
 - exact Dr.
Qed.
(* One pair in front of the gap G and the list L: its head becomes one word w in front of L, with the cells of a turn. A head directly in front of G must
   die in full, so G stays whole. Any other head that is not full pays out of the first marker that it meets. *)
Lemma pair_word k i n m G X c l (z:nat) L :
 3<=k -> list_read.fits k (i+3) -> diesAt k i m -> expOK i (n+1) -> (capK k<=tokJ k i (n+1))%Z -> m+1<=n -> behind k false G z L -> m+2<=n \/ (tokJ k (i+2) (m+3)<=14)%Z ->
 TrS k (i+2) n G (tapeOf L X) (residual k (i+2) 2 l) c ->
 exists w dst,c -[tm]->+ dst /\ TrS k (i+4) (m+1) (L6K k) (tapeOf (w++L) X) l dst /\ cellsOf w+m=PK k+2+n /\ wordsOf w=0 /\ behind k false (L6K k) (cellsOf w+z) (w++L).
Proof.
 intros K Fit (Low & Cap) E C N Wide Room Start. assert (Y:expOK (i+2) (m+3)) by (unfold expOK in *;lia).
 pose proof (proj1 (large_scale k K)) as Big. assert (Pe:PK k=2*P0K k+2) by reflexivity.
 pose proof (tok_div3 k (i+2) (m+3)) as D3. pose proof (KR_UKg (PK k)) as Ku. pose proof (merge_token.rem_nonneg k _ _ K Y) as X0.
 set (x:=remT k (i+2) (m+3)) in *. set (P:=PK k) in *. change (UKg P) with (tollL P) in Ku. set (q:=n-S m). set (xs:=map (mark k i) (seq (m+3) q)).
 assert (Xs:Forall (ranged (PK k)) xs) by (apply (markers_paid k i n);[exact K|lia|unfold q;lia|exact E|exact C]).
 assert (Lx:length (xs++[G])=q+1) by (unfold xs;rewrite length_app,length_map,length_seq;reflexivity).
 assert (Tail:forall g ys,ranged (PK k) g -> rN g=1 -> Forall (ranged (PK k)) ys -> behind k true g (length (ys++[G])+z) (marksOf (ys++[G])++L)).
 { intros g ys Bg R1 Ys. unfold marksOf. rewrite length_app,map_app,<-app_assoc,<-Nat.add_assoc. apply (behind_marks k _ _ ys true g (Forall_cons _ Bg Ys) ltac:(lia)).
   intros b e Be Re B. exact (behind_mark _ _ _ _ _ _ Be (fun X=>proj2 (B X)) Wide). }
 (* Below the toll the first marker pays. *)
 assert (Front:(x<tollL P)%Z -> exists H ys,xs++[G]=H::ys /\ ranged (PK k) (price_register.leanGap P x H) /\ behind k true (price_register.leanGap P x H) (length ys+z) (marksOf ys++L)).
 { intro T. destruct q as [|r] eqn:Q.
   - destruct Room as [Bad|Bad];lia.
   - destruct (lean_price k i (m+3) K ltac:(unfold expOK in *;lia) ltac:(lia)) as (D & Rs). do 2 eexists. exact (conj eq_refl (conj D (Tail _ _ D Rs (Forall_inv_tail Xs)))). }
 assert (Di:dies P x (marksOf (xs++[G]))).
 { destruct (Z.le_gt_cases (tollL P) x) as [T|T];[left;exact T|right]. destruct (Front T) as (H & ys & Eq & (Pay & _) & _).
   split;[exact T|]. split;[exact (price_drop k (i+2) (m+3) K Y ltac:(lia))|]. exists H,(marksOf ys). rewrite Eq. split;[reflexivity|]. unfold row_order.lean_room. unfold price_register.leanGap in Pay. lia. }
 destruct (dead_turn P x _ ltac:(lia) X0 Di) as (_ & Cw & W0). pose proof (dead_app P x _ L Di) as (DiL & App). rewrite cellsOf_marks,Lx in Cw. rewrite wordsOf_marks in W0.
 pose proof (proj1 (dead_turn P x _ ltac:(lia) X0 DiL) X) as Turn. rewrite App,tapeOf_app,tapeOf_marks in Turn.
 pose proof (trail_turn k K (i+2) n m G (tapeOf L X) (L6K k) [] (tapeOf (deadOn P x (marksOf (xs++[G]))++L) X) l c) as Go. rewrite Nat.add_sub,<-(Nat.add_assoc i 2 2) in Go.
 destruct (Go ltac:(unfold list_read.fits in *;lia) ltac:(lia) Cap Turn Start) as (dst & Run & At).
 do 2 eexists. split;[exact Run|]. split;[exact At|]. split;[rewrite Cw;unfold q,P;clear - N;lia|]. split;[exact W0|].
 destruct (last_gap k K) as (G6 & R6). intros y Sz. split;[exact (ranged_up _ _ _ (Nat.le_max_l _ _) G6)|]. fold P in R6. rewrite R6,<-App. rewrite Cw in Sz. fold P in Sz|-*.
 apply dead_leads;[pose proof (Nat.le_max_l P (roomOf (y+2)));unfold regSize;lia|exact DiL| |].
 - intro T. replace (m+3) with (S (m+2)) in * by (clear;lia). destruct (full_price k (i+2) (m+2) K ltac:(lia) Y Cap ltac:(lia)) as (D & Rs).
   replace ((14-tokJ k (i+2) (S (m+2)))/3)%Z with (x-tollL P)%Z in D,Rs by (clear - D3 Ku;lia). rewrite (Nat.add_shuffle0 y 2 P),(Nat.add_shuffle0 y 2 (P+2)),<-(Nat.add_assoc y P 2).
   destruct (Tail _ _ D Rs Xs (y+(P+2)) ltac:(rewrite Lx;replace (y+(P+2)+(q+1+z)) with (y+(P+2+(q+1)+z)) by (clear;lia);exact Sz)) as (A & B). replace (y+2+P) with (y+(P+2)) by (clear;lia). exact (conj A B).
 - intros H r Eq T. destruct (Front T) as (H1 & ys & Eq1 & _ & Next). rewrite Eq1 in Eq. injection Eq as <- <-.
   apply (f_equal (@length _)) in Eq1. rewrite Lx in Eq1. cbn [length] in Eq1.
   destruct (Next (y+(P+3)) ltac:(replace (y+(P+3)+(length ys+z)) with (y+(P+2+(q+1)+z)) by (clear - Eq1;lia);exact Sz)) as (A & B).
   replace (y+2+(P+1)) with (y+(P+3)) by (clear;lia). replace (y+2+(P+3)) with (y+(P+3)+2) by (clear;lia). split;[|exact (conj A B)].
   pose proof (proj2 (mark_price k (i+2) (m+3) K Y ltac:(lia))) as Lt. unfold mark in Lt. rewrite Z2N.id in Lt by lia. fold P in Lt.
   pose proof (register_size.compare_p4 P (regSize P (y+2)) (Nat.le_max_l _ _)). lia.
Qed.
(* All pairs that are left, in front of the gap G and the list L. Behind the first word every head dies at least three tokens before the end of its trail, so only
   the first head can stand directly in front of G. The last head dies at the count b. Every pair adds a turn of P + 3 cells. *)
Theorem trail_rest k X l b v : 3<=k -> 1<=b -> forall i n q G z L c,
 2*b<=i+2*v -> diesAt k (i+2*v) b -> list_read.fits k (i+3+2*v) -> 2<=i -> q<=n -> 2*q<=i -> (tokJ k (i+2) (q+2)<capK k)%Z -> expOK i (n+1) -> (capK k<=tokJ k i (n+1))%Z ->
 behind k false G z L -> q<n \/ (tokJ k (i+2) (q+2)<=14)%Z -> TrS k (i+2) n G (tapeOf L X) (residual k (i+2) (2+2*v) l) c ->
 exists w dst,c -[tm]->* dst /\ TrS k (i+4+2*v) (b+1) (L6K k) (tapeOf (w++L) X) l dst /\ cellsOf w+(b+1)=S v*(PK k+3)+n /\ wordsOf w=0 /\ behind k false (L6K k) (cellsOf w+z) (w++L).
Proof.
 intros K B. induction v as [|v IH];intros i n q G z L c V End Fit I Q Qi Early E C Wide Room Start;
  (assert (Near:forall m,m<q -> m+2<=n \/ (tokJ k (i+2) (m+3)<=14)%Z) by (intros m M;destruct Room as [Room|Room];[left;lia|destruct (Nat.eq_dec q (m+1)) as [->|Ne];[right;replace (m+3) with (m+1+2) by lia;exact Room|left;lia]]));
  (destruct (head_dies k i _ b q K I B V End Qi Early) as (m & (M1 & M) & D);rewrite residual_app in Start;
   destruct (pair_word k i n m G X c _ z L K ltac:(unfold list_read.fits in *;lia) D E C ltac:(lia) Wide (Near m M) Start) as (w & mid & Run & Mid & C1 & W1 & Bh)).
 - rewrite Nat.mul_0_r,!Nat.add_0_r in *. pose proof (one_crossing k i m b K ltac:(lia) V D End). subst b.
   exists w,mid. split;[exact (progress_evstep _ _ _ Run)|]. split;[exact Mid|]. split;[lia|exact (conj W1 Bh)].
 - replace (i+2*S v) with (i+2+2*v) in V,End by lia. replace (2*S v) with (2+2*v) in * by lia. replace (i+4) with (i+2+2) in Mid by lia.
   destruct (IH (i+2) (m+1) (m-1) (L6K k) _ (w++L) mid V End ltac:(unfold list_read.fits in *;lia) ltac:(lia) ltac:(lia) ltac:(lia) (sooner k i m K M1 ltac:(lia) D)
     ltac:(unfold expOK;lia) ltac:(rewrite <-Nat.add_assoc;exact (proj2 D)) Bh ltac:(left;lia) Mid) as (w' & dst & Run2 & Last & C2 & W2 & Bh2).
   exists (w'++w),dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Run) Run2)|]. rewrite <-app_assoc,cellsOf_app,wordsOf_app.
   split;[replace (i+4+(2+2*v)) with (i+2+4+2*v) by lia;exact Last|]. split;[lia|]. split;[lia|rewrite <-Nat.add_assoc;exact Bh2].
Qed.
Lemma tail_turns o m h : let k:=S m+2 in let i:=firstIndex o h-2 in let b:=tailSeedO o m in
 2<=firstIndex o h -> 2*h+4<=cntA m o ->
 exists v,turnsLeftO o m h=S v /\ (1<=b /\ 2*b<=i+2*v /\ diesAt k (i+2*v) b) /\
 firstIndex o h+2*S v=trailEnd o m /\ list_read.fits k (firstIndex o h+2*S v-1) /\
 forall l,leftFrom k (firstIndex o h) l=residual k (firstIndex o h) (2*S v) (leftFrom k (trailEnd o m) l).
Proof.
 intros k i b I N.
 destruct (turns_specO o m h N) as (U & Lc). set (u:=turnsLeftO o m h) in *. destruct u as [|v];[lia|].
 assert (Lp:1<=leftCountO o m<=2) by (unfold leftCountO;destruct (Nat.even _);lia).
 pose proof (list_count o m) as Z. fold k in Z.
 assert (E:firstIndex o h+2*S v=trailEnd o m) by (unfold trailEnd,firstIndex in *;lia).
 exists v. split;[reflexivity|]. split;[|split;[exact E|]].
 { destruct (last_mark m (leftCountO o m) Lp) as (X & C). fold k (tailSeedO o m) b in X,C. unfold expOK in X.
   replace (listEnd k-(leftCountO o m+1)) with (i+2*v+2) in X,C by (unfold i,firstIndex in *;lia).
   split;[unfold b,tailSeedO;destruct (Nat.even m);lia|]. split;[lia|exact C]. }
 split;[apply (list_fits o);unfold trailEnd in E;lia|]. intro l. rewrite <-E. apply left_split.
 unfold trailEnd in E. lia.
Qed.
(* The pass from the pair h to the end of the trail, with the list L behind its last gap g. The head dies in full and leaves g whole. Its words w then stand in
   front of L. *)
Theorem trail_pass o m l h t g R L c : let k:=S m+2 in let a:=firstIndex o h in let i:=a-2 in
 2*h+4<=cntA m o -> expOK i (2+t) -> (tokJ k (i+2) (t+2)<=14)%Z -> (capK k<=tokJ k i (t+1))%Z -> ranged (Pnx (PK k)) g -> follows (PK k) false (rN g) L ->
 TrS k a t g (tapeOf L R) (leftFrom k a l) c ->
 exists w dst,c -[tm]->* dst /\ tailAt o m l (tapeOf (w++L) R) dst /\ cellsOf w+(tailSeedO o m+1)=turnsLeftO o m h*(PK k+3)+t /\ wordsOf w=0 /\ behind k false (L6K k) (cellsOf w+0) (w++L).
Proof.
 intros k a i N E Full C G Next Start. assert (K:3<=k) by (unfold k;lia).
 pose proof (TrS_four k _ _ _ _ _ _ Start) as A4.
 destruct (tail_turns o m h ltac:(fold a;lia) N) as (v & U & (B1 & B2 & Last) & End & Fit & Rest). fold k a i in B2,Last,End,Fit,Rest.
 rewrite U,Rest in *. unfold tailAt. fold k. rewrite <-End in *. clear U Rest End. assert (Ea:a=i+2) by (unfold i;lia). rewrite Ea in *.
 replace (2*S v) with (2+2*v) in * by lia. rewrite Nat.add_assoc,<-(Nat.add_assoc i 2 2) in *. pose proof (capK_big k K) as Cb.
 exact (trail_rest k R _ _ v K B1 i t t g 0 L c B2 Last ltac:(unfold list_read.fits in *;lia) ltac:(lia) (le_n _) ltac:(unfold expOK in E;lia)
  ltac:(lia) ltac:(unfold expOK in *;lia) C (behind_follows _ _ _ _ G Next) (or_intror Full) Start).
Qed.
