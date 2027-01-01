(* A register crosses what lies at the far side, a train or a frozen word, and leaves a suffix of nearly the same size. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require frozen_train frozen_v_pure root_turn rung_need parent_dies.
From L3 Require Import frozen_word margin_law merge_token row_visit size_regular.
Import ListNotations.
Import machine_rules tape_walk register_end frozen_word register_jump register_round sweep_tape register_cells reading_table reading_step
 frozen_contact frozen_contact_table margin_small register_residue margin_law train_step visit_leave register_state margin_range merge_token
 register_end frozen_v_pure frozen_train rear_forms raw_register.
Local Open Scope nat_scope.
(* A contact leaves the word of a register that had no head digit as KE. The rows
   above ask only for an interval that contains its width. *)
Definition suffixAt k p r := leftBy k (exitHead 0 k) p r.
Definition suffix s p := suffixAt s p 0inf.
Lemma suffix_blank s p a : suffixAt s p ([S0]^^a *> 0inf)=suffix s p.
Proof. unfold suffix. rewrite zeros_inf. reflexivity. Qed.
Definition tailAt (Tail:nat->Prop) R := exists s p,suffix s p=R /\ Tail p.
(* The register crosses the far side, pays v and leaves a suffix. *)
Definition leaves (Tail Band:nat->Prop) l src :=
 exists s p v,Tail p /\ Band v /\ src -[tm]->+ row_visit.ready l ([S0]^^v *> suffix s p).
(* Every far side does the same. Let s be its size and that of the register
   together. The suffix has size s, s+1 or s+2, and the price is about 4^s. *)
Definition about s v := (register_size.p4 s<=Z.of_nat (v+2)<=2048*register_size.p4 s+2)%Z.
Definition crosses s := leaves (fun p=>s<=p<=s+2) (about s).
(* A register crosses the word that an earlier one left, or the far train. Every contact is a row of the table frozen_contact_table,
   every train is unit_low and every end is read_low, so one margin holds from the first contact to the last register. *)
(* The wake of a word (frozen_contact.word_wakes) for the word of every kind; a counts the blanks used behind it. *)
Lemma left_wakes j t p s x d y g : let u:=train_size t (S p) in 9<=p -> prepared t (6*Lp u) s x -> Train x (dtsN u) d -> Read d (endBy j) (N.of_nat g) y ->
 exists a len,reading_step.StepOKL s (fun r=>leftBy j 0 p ([S0]^^a *> r)) len y /\ a<=len<=17*Lp (S p)+9*S p+80+g.
Proof.
 intros u P Pre Tr En. destruct (left_word j p) as (Y & U & E & O). set (v:=isV j) in *. set (T:=kT j) in *.
 assert (Lu:p<=u<=S p /\ Lp p<=Lp u<=Lp (S p)) by (unfold u;destruct t;cbn [train_size Lp];replace (S p-1) with p by lia;lia).
 pose proof (register_climb.Lp_ge p) as L0. assert (L1:Lp (S p)=4*Lp p+1) by reflexivity.
 assert (Cl:5<=closing v T<=10) by (unfold closing,v,T;destruct j;cbn;lia).
 assert (C:rl (Tp::T1::Y)+tlen U<=9*S p+14).
 { pose proof (fall_free.reg_cells v T (blk (S p) (Lp (S p)-2)) (fall_free.blk_ne (S p) _ ltac:(lia))) as C. rewrite blk_len in C. fold v T in E. rewrite (f_equal fst E : register_head.rin v [0] _=_),(f_equal snd E : register_head.tin v T _=_) in C. cbn [fst snd] in C.
   pose proof (word_bounds.cellsW_le (blk (S p) (Lp (S p)-2))) as W. rewrite blk_len in W. unfold closing in *.
   assert (tlen T<=1) by (unfold T;destruct j;cbn;lia). destruct v;lia. }
 set (n:=8*Lp u+4*S p+3+closing v T-(rl (Tp::T1::Y)+tlen U)).
 replace (endBy j) with (endW v T) in En by (unfold v,T;destruct j;reflexivity).
 exists (n+g),(8*Lp u+4*S p+9+closing v T+g). split;[|unfold n;lia].
 exact (word_wakes t v T (S p) Y U n g s x d y _ (kT_ok j) ltac:(lia) ltac:(fold u;lia) E ltac:(fold u;unfold n;lia) Pre Tr En
   (fun r=>O _)).
Qed.
Local Opaque BQ.
(* What a register of kind KE or K1 has become when it has read the end of a train. Seen as KE, its head count
   stays at the train of kind K1 and changes at the other two. *)
Lemma mark_row j k h q g : k<>KV -> h<=1 ->
 exists k' q' b',after (k,h,q,2) (endBy j) g=Some (k',exitHead (exitHead (1-exitHead h k) j) k',q',b') /\ q+1+h<=q'<=q+3.
Proof.
 intros K Hh. assert (C:h=0 \/ h=1) by lia.
 destruct j,k;try contradiction;destruct C as [-> | ->];do 3 eexists;(split;[refine (f_equal Some (f_equal2 pair (f_equal2 pair (f_equal2 pair _ _) _) _));reflexivity|unfold sizeOf;cbn [more turn Nat.eqb];lia]).
Qed.
(* A register crosses the word of kind j that a stopped one left. If the contact t wakes the word, the register reads
   the train in it, and the row of the table for the end of that train says what it has become. *)
Theorem cross_frozen r P t j p h q b s k' h' q' b' : (1<=r)%Z -> 9<=p<P -> (forall d,bokP b d -> accepts t d) ->
 margin r (p4 P) (sourceK t) h q b s ->
 after (kind (contact t),headOf (contact t) h,sizeOf (contact t) h q+train_size t (S p),2) (endBy j) (N.of_nat (paid4 P))=Some (k',h',q',b') ->
 exists a len st,reading_step.StepOKL s (fun x=>leftBy j 0 p ([S0]^^a *> x)) len st /\ margin r (p4 P) k' h' q' b' st /\ (lower s -> lower st) /\
  a<=len /\ (Z.of_nat len<=40*p4 P)%Z.
Proof.
 intros R Room Acc M Row. set (u:=train_size t (S p)) in *. set (v:=sizeOf (contact t) h q) in *.
 assert (Ut:p<=u<=S p /\ kind (contact t)<>KV) by (unfold u,v;clear;destruct t;cbn;repeat split;first [discriminate|lia]).
 destruct Ut as (Ut & Kt).
 pose proof (register_size.compare_p4 4 p ltac:(lia)) as Big. change (p4 4) with 256%Z in Big.
 pose proof (register_size.compare_p4 p u ltac:(lia)) as U1. pose proof (register_size.compare_p4 u P ltac:(lia)) as U2.
 pose proof (register_size.compare_p4 (S p) P ltac:(lia)) as U3. rewrite fourS in U3. pose proof (paid4_eq P) as Pay.
 assert (Lu:(8*p4 u-2=Z.of_nat (6*Lp u))%Z) by (pose proof (Lp_Z u) as L1;rewrite fourS in L1;clear - L1;lia).
 destruct (contact_margin r (p4 P) t h q b s (6*Lp u) (nextB t) R ltac:(lia) M ltac:(clear - U1 Lu Big;lia) ltac:(destruct (isV (sourceK t));clear - Lu U1 U2 Big;lia)
   ltac:(rewrite <-room_Z;exact (contact_residue t _ u Acc))) as (a & Pre & Ma & La). fold v in Ma.
 destruct (unit_low r P _ (headOf (contact t) h) v (nextB t) a u R ltac:(lia) Kt ltac:(lia) ltac:(left;lia) Ma) as (d & T & Next & Ld).
 destruct (read_low r (p4 P) _ (headOf (contact t) h) (v+u) 2 d (endBy j) (N.of_nat (paid4 P)) _ _ _ _ R ltac:(lia) ltac:(lia) Next ltac:(clear - U3 Pay Big;lia) Row) as (e & E & Good & Le).
 destruct (left_wakes j t p _ _ _ _ _ ltac:(lia) Pre T E) as (n & len & Step & Ln).
 exists n,len,e. split;[exact Step|]. split;[exact Good|]. split;[exact (fun Lo=>Le (Ld (La Lo)))|]. split;[exact (proj1 Ln)|].
 pose proof (Lp_Z (S p)) as L1. pose proof (row_constants.p4_lin (S p) ltac:(lia)) as L2. rewrite !fourS in L1. rewrite fourS in L2. clear - Ln L1 L2 Pay U3 Big. lia.
Qed.
(* The same for the train that a dead register of kind j left: no contact, and the row for its end says what the register has become.
   d is the register behind the train. *)
Lemma dead_end r P j k p h q s d k' h' q' b' : (1<=r)%Z -> 4<=p<P -> Train s (dtsN (S (S p))) d -> margin r (p4 P) k h q 2 d ->
 after (k,h,q,2) (endBy j) (N.of_nat (paid4 P))=Some (k',h',q',b') ->
 exists len st,reading_step.StepOKL s (fun x=>leftBy j 1 p ([S0]^^(paid4 P) *> x)) len st /\ margin r (p4 P) k' h' q' b' st /\
  paid4 P<=len /\ (Z.of_nat len<=40*p4 P)%Z.
Proof.
 intros R Room T M Row. pose proof (register_size.compare_p4 (S p) P ltac:(lia)) as Pp. pose proof (four_pos p). rewrite fourS in Pp.
 pose proof (register_size.compare_p4 4 p ltac:(lia)) as Big. change (p4 4) with 256%Z in Big. pose proof (paid4_eq P) as Pay.
 destruct (read_low r (p4 P) _ _ _ 2 d (endBy j) (N.of_nat (paid4 P)) _ _ _ _ R ltac:(lia) ltac:(lia) M ltac:(lia) Row) as (st & E & Good & _).
 pose proof (train_ok _ _ _ _ _ _ T E) as Step. rewrite Nat2N.id in Step.
 do 2 eexists. split;[exact Step|]. split;[exact Good|]. split;[lia|].
 assert (length (cells (endBy j))<=16) by (clear;destruct j;cbn;lia).
 pose proof (mass_formula (S (S p))) as F. pose proof (row_constants.p4_lin (S p) ltac:(lia)) as L2. rewrite !fourS in *. lia.
Qed.
Theorem cross_dead r P j k p h q b s k' h' q' b' : (1<=r)%Z -> 4<=p<P -> k<>KV -> margin r (p4 P) k h q b s ->
 after (k,h,q+S (S p),2) (endBy j) (N.of_nat (paid4 P))=Some (k',h',q',b') ->
 exists len st,reading_step.StepOKL s (fun x=>leftBy j 1 p ([S0]^^(paid4 P) *> x)) len st /\ margin r (p4 P) k' h' q' b' st /\ paid4 P<=len /\ (Z.of_nat len<=40*p4 P)%Z.
Proof.
 intros R Room K M Row. destruct (unit_low r P k h q b s (S (S p)) R ltac:(exact (register_size.compare_p4 4 P ltac:(lia))) K ltac:(lia) ltac:(left;lia) M) as (d & T & N & _).
 destruct (dead_end r P j k p h _ s d _ _ _ _ R Room T N Row) as (len & st & Step & Good & Len). exact (ex_intro _ len (ex_intro _ st (conj Step (conj Good Len)))).
Qed.
(* Any register of kind KE or K1 crosses the suffix of an earlier one and keeps its margin. It uses a of the blanks
   behind it. Where the kinds are known, cross_dead and cross_frozen give the exact size. *)
Theorem cross_suffix r P s0 p k h q b s :
 (1<=r)%Z -> 9<=p<P -> k<>KV -> (k=K1 -> h=1) -> h<=1 -> margin r (p4 P) k h q b s ->
 exists a len st k' u b',reading_step.StepOKL s (fun r=>suffixAt s0 p ([S0]^^a *> r)) len st /\
  margin r (p4 P) k' (exitHead (exitHead h k) k') u b' st /\ q+p+3<=u<=q+p+5 /\ a<=len /\ (Z.of_nat len<=40*p4 P)%Z.
Proof.
 intros R0 Room NV1 Head Hh H. pose proof (register_size.compare_p4 (S p) P ltac:(lia)) as Pp. pose proof (four_pos p). rewrite fourS in Pp.
 pose proof (register_size.compare_p4 4 p ltac:(lia)) as Big. change (p4 4) with 256%Z in Big. pose proof (paid4_eq P) as Pay. assert (Bg:(256<=p4 P)%Z) by lia.
 assert (Cases:s0=K1 \/ s0<>K1) by (destruct s0;[right|left|right];first [reflexivity|discriminate]).
 assert (Kc:k=KE \/ k=K1) by (destruct k;[left|right|contradiction];reflexivity).
 destruct Cases as [->|S0K].
 - destruct Kc as [-> | ->];[|rewrite (Head eq_refl) in *].
   all: destruct (cross_dead r P K1 _ p _ q b s _ _ _ _ R0 ltac:(lia) NV1 H eq_refl) as (len & d & T & Good & Len).
   all: exists (paid4 P); do 5 eexists; (split;[exact T|]); (split;[exact Good|]).
   all: unfold sizeOf;cbn [more turn Nat.eqb];split;[lia|]; split;lia.
 - destruct (open_any _ _ _ _ _ _ _ R0 Bg H) as (Hd & I & _ & -> & LH & _).
   assert (Pick:exists t,sourceK t=k /\ accepts t (bres I) /\ (k=KE /\ t=FromE \/ k=K1 /\ h=1 /\ (t=FromEven \/ t=FromOdd))).
   { destruct Kc as [-> | ->];[exists FromE;repeat split;auto|]. pose proof (bres_lt I) as Lt. specialize (Head eq_refl).
     destruct (bres I) as [|[|[|[|]]]] eqn:Eb;[exists FromEven|exists FromOdd|exists FromEven|exists FromOdd|lia];cbn;repeat split;auto 6. }
   destruct Pick as (t & Src & Ab & Pick). clear Kc.
   assert (Acc:forall d,bokP (bres I) d -> accepts t d) by (intros d [[_ ->]|[[E _]|[E _]]];pose proof (bres_lt I);[exact Ab|lia|lia]).
   assert (H1:margin r (p4 P) (sourceK t) h q (bres I) (k,Hd,q,I)).
   { rewrite Src. split;[|exact (proj2 H)]. split;[reflexivity|]. split;[exact LH|]. split;[reflexivity|]. left. exact (conj (bres_lt I) eq_refl). }
   assert (Kt:kind (contact t)<>KV /\ headOf (contact t) h<=1) by (clear - Hh;destruct t;unfold headOf,flipH;cbn [contact kind turn];try destruct (Nat.eqb h 1);split;first [discriminate|lia]).
   destruct (mark_row s0 (kind (contact t)) (headOf (contact t) h) (sizeOf (contact t) h q+train_size t (S p)) (N.of_nat (paid4 P)) (proj1 Kt) (proj2 Kt)) as (k' & u' & b' & Row & Sz).
   destruct (cross_frozen r P t s0 p h q _ _ _ _ _ _ R0 Room Acc H1 Row) as (n & len & e & Step & Good & _ & Le).
   exists n,len,e,k',u',b'. split;[destruct s0;[exact Step|contradiction|exact Step]|].
   assert (Cl:exitHead (1-exitHead (headOf (contact t) h) (kind (contact t))) s0=exitHead h k /\ q+p+3<=u' <=q+p+5).
   { clear - Pick Sz Hh S0K. destruct s0;[|contradiction|];destruct h as [|[|h]];try (exfalso;lia);destruct Pick as [(-> & ->)|(-> & Eh & [-> | ->])];try discriminate Eh;unfold headOf,sizeOf in *;cbn [train_size contact kind turn more flipH Nat.eqb exitHead] in *;lia. }
   rewrite (proj1 Cl) in Good. split;[exact Good|]. split;[exact (proj2 Cl)|]. split;lia.
Qed.
Local Opaque BQ.
(* The end of a register that may stand anywhere: M is what it has spent, and v is what it leaves in front. *)
Theorem gap_leaf st M l g r c : holding st M l ([S0]^^g *> r) c -> endOK st -> (endNeed st<=Z.of_nat g)%Z ->
 exists v,Z.of_nat v=(Z.of_nat M+endGap st)%Z /\ c -[tm]->+ row_visit.ready l ([S0]^^v *> endTail st ([S0]^^(Z.to_nat (Z.of_nat g-endNeed st)) *> r)).
Proof.
 intros (W & G & n & R & <- & ->) Ok Need. destruct (gap_end st W G g Ok R Need l n r) as (y & Run & Price). exists y. exact (conj Price Run).
Qed.
(* On blank tape every gap is there. *)
Corollary blank_leaf y k Hd u V M l c : let st:=(k,Hd,u,V) in
 holding st M l 0inf c -> length Hd=exitHead 0 k -> endOK st -> y+2<=u<=y+4 ->
 (p4 y<=endGap st /\ Z.of_nat M+endGap st<=2048*p4 y)%Z -> crosses y l c.
Proof.
 intros st Hold Head Ok U Price. rewrite <-(tape_walk.zeros_inf (Z.to_nat (endNeed st))) in Hold.
 destruct (gap_leaf st M l _ _ c Hold Ok ltac:(lia)) as (v & Pay & Run).
 rewrite tape_walk.zeros_inf in Run. unfold st in Run. cbn [endTail] in Run. rewrite Head in Run.
 exists k,(u-2),v. split;[lia|]. split;[unfold about;lia|exact Run].
Qed.
(* Every margin pays for the end. A margin of an eighth of the range leaves a sixteenth of the size, and stays below its upper end. *)
Lemma margin_end r X k h u b st : (1<=r)%Z -> (0<=X)%Z -> 21<=u -> h<=1 -> margin r X k h u b st ->
 exists Hd V,st=(k,Hd,u,V) /\ length Hd=h /\ endOK st /\
  (p4 (u-15)<=endGap st<=8*p4 u /\ (r<=8 -> p4 u<=16*endGap st /\ 8*endGap st<=63*p4 u))%Z /\ (0<=endNeed st<=16*p4 u)%Z.
Proof.
 intros R X0 U H1 M. pose proof (BQ_small u U) as Q. pose proof (BQ_ge u) as Q2. pose proof (four_pos u) as Q3.
 destruct (margin_rate.inside r X k h u b st R X0 M) as (Hd & V & m & -> & Len & _ & M' & Cap & L & K0). clear M. rename M' into M.
 assert (Mz:(r<=8 -> zl (k,Hd,u,V)<=16*m)%Z) by (intro R8;unfold margin_rate.dn,margin_rate.nu in L;clear - R R8 L K0 Cap;nia).
 assert (Far:(p4 u=1073741824*p4 (u-15))%Z) by (replace u with (15+(u-15)) at 1 by lia;apply p4plus).
 clear L. exists Hd,V. split;[reflexivity|]. split;[exact Len|].
 assert (Lu:(8*Z.of_nat (Lp (u-1))<=3*p4 u)%Z) by (pose proof (Lp_Z (u-1)) as E;replace (S (u-1)) with u in E by lia;lia).
 pose proof (visit_landing.Tthr_range u) as Cw.
 assert (Ts:(-4<=tofs k<=1)%Z) by (destruct k;cbn;lia).
 destruct Hd as [|d [|]];[| |cbn in Len;lia];destruct k;cbn [zl Mg endOK endGap endNeed length] in *;
  try (destruct M as (D1 & M);destruct d as [|[|]];[| |lia]);change (tlen (kT KE)) with 0;rewrite ?fourS in *;clear - U Q Q2 Q3 Lu Cw Ts Mz M K0 Cap Far;lia.
Qed.
(* A register that has crossed an object, a word or a train, and keeps a margin of an eighth ends there. It has used a of the gap g behind the object, its end
   takes at most 32*4^u more, and any word r may follow. *)
Theorem margin_gap r0 X k h u b st s (obj:side->side) a len B l g r c : (1<=r0<=8)%Z -> (0<=X)%Z -> 21<=u -> h<=1 -> margin r0 X k h u b st ->
 reading_step.StepOKL s (fun x=>obj ([S0]^^a *> x)) len st -> a<=len -> holding s B l (obj ([S0]^^g *> r)) c -> (8*Z.of_nat (B+len)<=p4 u)%Z -> (32*p4 u<=Z.of_nat g)%Z ->
 exists v f,(p4 u<=16*Z.of_nat (v+2)<=128*p4 u+32)%Z /\ (Z.of_nat g-32*p4 u<=Z.of_nat f<=Z.of_nat g)%Z /\
  c -[tm]->+ row_visit.ready l ([S0]^^v *> leftBy k h (u-2) ([S0]^^f *> r)).
Proof.
 intros R X0 U H1 M Step A Hold Mass Gap. destruct (margin_end r0 X k h u b st (proj1 R) X0 U H1 M) as (Hd & V & -> & Len & Ok & (_ & Price) & Need). specialize (Price (proj2 R)).
 pose proof (four_pos u). replace g with (a+(g-a)) in Hold by lia. rewrite zeros_add in Hold. destruct (pass_word _ _ _ _ _ _ _ _ Step Hold) as (d & Run & End).
 destruct (gap_leaf _ _ l (g-a) r d End Ok ltac:(lia)) as (v & Pay & Go). cbn [endTail] in Go. rewrite Len in Go.
 exists v. eexists. split;[lia|]. split;[|exact (evstep_progress_trans _ _ _ _ Run Go)]. lia.
Qed.
(* On blank tape the gap is as long as it has to be. *)
Corollary margin_leaf y r X k u b st s (obj:side->side) a len B l c :
 (1<=r<=8)%Z -> (0<=X)%Z -> 21<=u -> margin r X k (exitHead 0 k) u b st -> reading_step.StepOKL s (fun x=>obj ([S0]^^a *> x)) len st -> a<=len ->
 holding s B l (obj 0inf) c -> y+2<=u<=y+4 -> (8*Z.of_nat (B+len)<=p4 u)%Z -> crosses y l c.
Proof.
 intros R X0 U M Step A Hold Y Mass. pose proof (four_pos u).
 pose proof (register_size.compare_p4 (2+y) u ltac:(lia)) as P1. pose proof (register_size.compare_p4 u (4+y) ltac:(lia)) as P2. rewrite p4plus in P1,P2. change (p4 2) with 16%Z in P1. change (p4 4) with 256%Z in P2.
 rewrite <-(tape_walk.zeros_inf (Z.to_nat (32*p4 u))) in Hold.
 destruct (margin_gap r X k (exitHead 0 k) u b st s obj a len B l _ 0inf c R X0 U ltac:(destruct k;cbn;lia) M Step A Hold Mass ltac:(lia)) as (v & f & Pay & _ & Run).
 rewrite tape_walk.zeros_inf in Run. exists k,(u-2),v. split;[lia|]. split;[unfold about;lia|exact Run].
Qed.
(* A register in front of a blanks may take them into its gap: its value is lower by a, and a margin of a fifth of the range becomes
   one of an eighth. *)
Lemma take_blanks X Y k Hd q V h b a B l r c : (1<=X)%Z -> margin 5 X k h q b (k,Hd,q,V) ->
 (64*Z.of_nat a<=p4 q)%Z -> (32*margin_rate.keep k Y<=Z.of_nat (1+h)*p4 q)%Z -> holding (k,Hd,q,V) B l ([S0]^^a *> r) c ->
 let V':=(V-Z.of_nat a)%Z in holding (k,Hd,q,V') (B+a) l r c /\ margin 8 Y k h q (bres V') (k,Hd,q,V').
Proof.
 intros X0 ((_ & Len & _) & m & M & L) G P (W & G0 & n & R & Sum & ->) V'. unfold V'. split.
 - exists W,(G0+N.of_nat a)%N,n. split;[exact (register_end.join_gap _ _ _ _ _ _ a R)|].
   split;[unfold clS in *;cbn [kindS] in *;lia|]. rewrite <-zeros_add. replace (N.to_nat G0+a) with (N.to_nat (G0+N.of_nat a)) by lia. reflexivity.
 - split;[repeat split;[exact Len|left;exact (conj (register_residue.bres_lt _) eq_refl)]|]. exists (m-Z.of_nat a)%Z.
   subst h. destruct Hd as [|x [|]];[| |contradiction];cbn [length] in P;unfold zl,margin_rate.dn,margin_rate.nu,margin_rate.keep in *;cbn [Mg] in *;
     (split;[clear L;lia|]);clear M;destruct k;cbn [isV] in *;clear - X0 G P L;lia.
Qed.
(* A register that has crossed an object with a blanks finds g there: the rest joins its gap. *)
Lemma open_gap X Y k h q b s obj a len st B l g r c : (1<=X)%Z -> margin 5 X k h q b st ->
 reading_step.StepOKL s (fun r=>obj ([S0]^^a *> r)) len st -> a<=g -> (64*Z.of_nat g<=p4 q)%Z -> (32*margin_rate.keep k Y<=Z.of_nat (1+h)*p4 q)%Z -> holding s B l (obj ([S0]^^g *> r)) c ->
 exists Hd V d,c -[tm]->* d /\ holding (k,Hd,q,V) (B+len+(g-a)) l r d /\ margin 8 Y k h q (bres V) (k,Hd,q,V).
Proof.
 intros X0 M Step A G P Hold. replace g with (a+(g-a)) in Hold by lia. rewrite zeros_add in Hold.
 destruct st as [[[j Hd] w] V]. pose proof M as ((-> & _ & -> & _) & _).
 destruct (pass_word _ _ _ _ _ _ _ _ Step Hold) as (d & Run & Next). exists Hd,(V-Z.of_nat (g-a))%Z,d.
 exact (conj Run (take_blanks X Y k Hd q V h b (g-a) _ l r d X0 M ltac:(lia) P Next)).
Qed.
Corollary cross_blank r0 s p q k h b st B l c : (1<=r0<=8)%Z -> 9<=p -> p+6<=q<=3*p -> k<>KV -> exitHead h k=0 -> h<=1 ->
 margin r0 (p4 (S p)) k h q b st -> (Z.of_nat B<=256*p4 q)%Z -> holding st B l (suffix s p) c -> crosses (p+q+1) l c.
Proof.
 intros R P Q K Hh H1 M Mass Hold. pose proof (four_pos p) as P0. pose proof (fourS p).
 destruct (cross_suffix r0 (S p) s p k h q b st ltac:(lia) ltac:(lia) K ltac:(intros ->;change (1-h=0) in Hh;lia) H1 M)
  as (a & len & e & k' & u & b' & Step & Good & U & A & Len). rewrite Hh in Good.
 pose proof (register_size.compare_p4 (6+p) q ltac:(lia)) as C. pose proof (register_size.compare_p4 (6+q) u ltac:(lia)) as D. rewrite p4plus in C,D. change (p4 6) with 4096%Z in C,D.
 exact (margin_leaf (p+q+1) r0 (p4 (S p)) k' u b' e st (suffixAt s p) a len B l c R ltac:(lia) ltac:(lia) Good Step A Hold ltac:(lia) ltac:(lia)).
Qed.
Import root_turn.
(* The two contacts beyond the rows, for both origins: a register K1 with a head digit crosses what the contact before left,
   a register KE without one what the turn before left. Each has then the kind and the head count of the other rear. *)
Theorem cross_behind o (a:bool) r P p q b s : let e:=(if a then 5 else 3)+(q+p) in
 (1<=r)%Z -> 9<=p<P -> margin r (p4 P) (if a then K1 else KE) (if a then 1 else 0) q b s ->
 exists n len st b',reading_step.StepOKL s (fun x=>leftBy (rearKind o a) (rearHead o a) p ([S0]^^n *> x)) len st /\
  margin r (p4 P) (rearKind o (negb a)) (rearHead o (negb a)) e b' st /\ n<=len /\ (Z.of_nat len<=40*p4 P)%Z.
Proof.
 intros e R Room M. pose proof (four_pos p). assert (E:e=(if a then 3 else 1)+(q+S (S p))) by (unfold e;destruct a;lia). clearbody e. subst e.
 destruct o,a.
  1: destruct (cross_dead r P K1 K1 p 1 q b s _ _ _ _ R ltac:(lia) ltac:(discriminate) M eq_refl) as (len & st & Dead).
  3: destruct (cross_dead r P KE K1 p 1 q b s _ _ _ _ R ltac:(lia) ltac:(discriminate) M eq_refl) as (len & st & Dead).
  4: destruct (cross_dead r P KV KE p 0 q b s _ _ _ _ R ltac:(lia) ltac:(discriminate) M eq_refl) as (len & st & Dead).
 1,3,4: destruct Dead as (Step & Good & La & Len);eexists _,len,st,_;split;[exact Step|];split;[exact Good|];split;[exact La|lia].
 destruct (cross_frozen r P FromE KE p 0 q b s K1 1 (1+(q+S (S p))) (rN (N.of_nat (paid4 P))) R Room (fun _ _=>I) M ltac:(unfold sizeOf;cbn;do 3 f_equal;lia)) as (n & len & st & Step & Good & _ & La & Len).
 exists n,len,st. eexists. split;[exact Step|]. exact (conj Good (conj La Len)).
Qed.
Local Transparent BQ.
Local Opaque margin_range.BQ.
(* With no blank before the frozen word it extends the register, whose value stays large under either head digit. *)
Lemma zero_row q p h I B l c : far_scale q p -> (p4 q<=4*(I+Z.of_nat h*p4 (S q)))%Z -> bres I=0 -> (Z.of_nat B<=p4 (S (p+q)))%Z ->
 holding (KV,[h],q,I) B l (right_at K1 p) c -> crosses (p+q) l c.
Proof.
 intros (P & _ & Q) Low M Cap. change (right_at K1 p) with (fzB (S p) ([S1] *> 0inf)). intros (x & G & n & R & Sum & ->).
 remember (S p) as r eqn:Er. set (y:=r+q). assert (Yo:p4 y=(4*p4 (p+q))%Z) by (rewrite <-fourS;f_equal;unfold y;lia). rewrite fourS in Cap. pose proof (four_pos r). pose proof (four_pos (p+q)). pose proof (four_pos y).
 pose proof (row_constants.p4_lin y ltac:(unfold y;lia)) as Lin. pose proof (compare_p4 4 q ltac:(lia)) as Q4. change (p4 4) with 256%Z in Q4.
 destruct R as (HH & _ & Mod & RX & V). unfold whole in *. cbn [length] in *. assert (Hle:h<=1) by (apply Nat.leb_le;exact HH).
 replace (2*q+1+1) with (S (2*q+1)) in RX by lia. set (T:=pC::pA::blk r (Lp r-2)). set (Low0:=(I+Z.of_nat 1*p4 (S q))%Z) in *.
 assert (Lw:(p4 q<=4*Low0)%Z) by (unfold Low0;rewrite fourS in *;clear - Low Hle Q4;nia).
 assert (I4:(Low0 mod 4=0)%Z) by (unfold Low0;rewrite fourS;unfold bres in M;clear - M;lia).
 destruct (raw_table.reads_down KV (2*q+1) x (N.to_nat G) (fun r0=>r0) RX ltac:(rewrite V;unfold Low0 in *;lia)
   ltac:(rewrite V;replace (_-_)%Z with Low0 by (unfold Low0;lia);exact I4)) as (z & RZ & VZ & j & Run).
 replace (val KV x-Z.of_nat (N.to_nat G))%Z with Low0 in VZ by (rewrite V;unfold Low0;lia).
 assert (LT:length T=S (S r)) by (unfold T;cbn [length];rewrite blk_len;reflexivity).
 pose proof (word_value.Ew_lb T) as D. pose proof (word_value.Ew_mod4 T) as (e & D4). rewrite LT in D.
 assert (Yq:p4 y=(p4 r*p4 q)%Z) by (unfold y;apply p4plus). pose proof (Z.mul_le_mono_nonneg_l _ _ (p4 r) ltac:(lia) Lw).
 pose proof (Z.mul_le_mono_nonneg_l 256 (p4 q) (p4 r) ltac:(lia) Q4).
 destruct (joins r (2*q+1) z RZ) as (w & RW & VW & Same);[fold T;rewrite VZ,!fourS in *;lia|]. fold T in VW. rewrite VZ in VW.
 pose proof RW as (_ & LW & IW). pose proof (digit_sum.sums _ IW) as (_ & Top0 & Top). rewrite LW in Top.
 replace (S (2*q+1)+2*S (S r)) with (2*(2+y)+1+1) in RW,Top by (unfold y;lia). rewrite pow_dig in Top by lia.
 change (fst (digit_sum.fin (dig K1 w))) with (digit_sum.fs (dig K1 w)) in Top.
 pose proof (p4plus 2 y) as Yy. change (p4 2) with 16%Z in Yy. unfold val in VW.
 set (v:=(2*digit_sum.fs (dig K1 w))%Z) in *. assert (Floor:(2*p4 y<=v)%Z) by (rewrite !fourS in *;lia).
 assert (V4:(v mod 4=0)%Z) by (rewrite VW,D4,!fourS;clear;lia).
 set (a:=3*j+n). assert (End:holding (K1,[h],2+y,(v-p4 (S (2+y)))%Z) (a+clS (K1,[h],2+y,(v-p4 (S (2+y)))%Z) w+0) l 0inf (cfgD KV z l a (fzB r ([S1] *> 0inf)))).
 { exists w,0%N,a. split;[|split;[reflexivity|exact (Same l a 0inf)]].
   split;[exact HH|]. split;[lia|]. unfold whole. cbn [length].
   replace (v-p4 (S (2+y))+Z.of_N 0+Z.of_nat 1*p4 (S (2+y)))%Z with v by lia. exact (conj V4 (conj RW eq_refl)). }
 assert (Cells:a+clS (K1,[h],2+y,(v-p4 (S (2+y)))%Z) w=n+clS (KV,[h],q,I) x+N.to_nat G+fzcl r+7).
 { pose proof (run_cells (KV,[h],q,I) x (N.to_nat G) _ _ (K1,[h],2+y,(v-p4 (S (2+y)))%Z) w 0 _ _ n a (word_app _ _ _ _ (word_fz r) (ex_intro _ [S1] (conj (fun t=>eq_refl) eq_refl))) word_id
    ltac:(intros l0 r0;change (cfgS _ w l0 a _) with (cfgD K1 w l0 a r0);rewrite <-(Same l0 a r0);apply Run)) as C. unfold clS in *. cbn [kindS length] in *. lia. }
 destruct (blank_leaf (p+q) K1 [h] (2+y) _ _ l _ End eq_refl ltac:(cbn [endOK length];lia) ltac:(lia)) as (s & u & t & A & Pd & Go).
 { cbn [endGap length]. assert (-4<=tofs K1<=1)%Z by (cbn;lia). rewrite Cells. pose proof (rung_need.frozen_width r ltac:(lia)). rewrite !fourS in *. lia. }
 exists s,u,t. refine (conj A (conj Pd (evstep_progress_trans _ _ _ _ _ Go))). exact (Run l n _).
Qed.
(* The register behind the crossed train meets the far word. *)
Theorem far_leaf j v z s b0 m l c :
 far_scale z v -> b0<4 -> margin 8 (p4 (S v)) KV 1 z b0 s -> (Z.of_nat m<=p4 (v+z))%Z ->
 holding s m l (right_at j v) c -> crosses (v+z) l c.
Proof.
 intros Scale Lb M Mass Hold. pose proof Scale as (S1 & S2 & S3). pose proof (four_pos v). pose proof (fourS v) as Sv.
 pose proof (compare_p4 (6+v) z ltac:(lia)) as C1. rewrite p4plus in C1. change (p4 6) with 4096%Z in C1.
 pose proof (compare_p4 z (v+z) ltac:(lia)) as C2.
 pose proof (compare_p4 4 (S v) ltac:(lia)) as Big. change (p4 4) with 256%Z in Big.
 assert (Done:forall obj len st k w b,reading_step.StepOKL s obj len st -> obj 0inf=right_at j v ->
   margin 8 (p4 (S v)) k (exitHead 0 k) w b st -> z+v+2<=w<=z+v+4 -> (Z.of_nat len<=180*p4 v)%Z -> crosses (v+z) l c).
 { intros obj len st k w b Step Eq Good Sz Len. rewrite <-Eq in Hold. pose proof (compare_p4 (2+(v+z)) w ltac:(lia)) as C3. rewrite p4plus in C3. change (p4 2) with 16%Z in C3.
   exact (margin_leaf (v+z) 8 (p4 (S v)) k w b st _ obj 0 _ _ _ _ ltac:(lia) ltac:(lia) ltac:(lia) Good Step (Nat.le_0_l _) Hold ltac:(lia) ltac:(lia)). }
 assert (Train:j<>K1 -> crosses (v+z) l c).
 { intro J. destruct (open_any 8 _ _ _ _ _ _ ltac:(lia) Big M) as (_ & _ & _ & _ & _ & _ & _ & Z2 & _). replace z with (lag train_step.FV 1+(z-1)) in M by (cbn;lia).
   (* the first two markers turn the register to another kind, whatever its last digit is *)
   destruct (train_front 8 (S v) 1 (S (S v)) (le_n _) ltac:(lia) Big train_step.FV (z-1) b0 s ltac:(lia) ltac:(intros _;split;[exact Lb|lia]) M) as (d & T & N).
   set (f:=trainFront train_step.FV b0) in *. assert (K:fK f<>KV /\ headDigit f 1=exitHead 1 (fK f) /\ lag f 1=0) by (unfold f;destruct b0 as [|[|b]];repeat split;discriminate).
   clearbody f. destruct K as (K & Hd & Lg). unfold frontAt in N. rewrite Hd,Lg in N. cbn [Nat.add] in N.
   destruct (mark_row j (fK f) (exitHead 1 (fK f)) (z-1+S (S v)) (N.of_nat (paid4 (S v))) K ltac:(destruct (fK f);cbn;lia)) as (k' & u & b' & Row & U).
   destruct (dead_end 8 (S v) j _ v _ _ s d _ _ _ _ ltac:(lia) ltac:(lia) T N Row) as (len & st & Step & Good & _ & Len).
   replace (exitHead (1-exitHead (exitHead 1 (fK f)) (fK f)) j) with 0 in Good by (destruct (fK f),j;first [reflexivity|contradiction]).
   exact (Done _ _ _ _ _ _ Step ltac:(cbv beta;rewrite tape_walk.zeros_inf;destruct j;[reflexivity|contradiction|reflexivity]) Good ltac:(destruct (fK f);cbn [exitHead Nat.sub] in U;lia) ltac:(lia)). }
 destruct j;[exact (Train ltac:(discriminate))| |exact (Train ltac:(discriminate))]. clear Train.
 destruct (Nat.eq_dec b0 0) as [Zero|Pos].
 - destruct s as [[[k Hd] q] J],M as ((-> & Len & -> & Bk) & m0 & M & L). destruct Hd as [|h [|]];try discriminate Len.
   unfold margin_range.zl,margin_rate.dn,margin_rate.nu,margin_rate.keep in L. cbn [isV] in L. destruct M as (_ & M).
   exact (zero_row z v h J m l c Scale ltac:(rewrite fourS;lia) ltac:(clear - Bk Zero;unfold bokP in Bk;lia) ltac:(rewrite fourS;lia) Hold).
 - set (t:=match b0 with 1=>FromV1 | 2=>FromV2 | _=>FromV3 end).
   assert (Vt:(sourceK t=KV /\ kind (contact t)=KE /\ headOf (contact t) 1=0 /\ sizeOf (contact t) 1 z=z) /\ v<=train_size t (S v)<=S v /\ forall d,bokP b0 d -> accepts t d).
   { unfold t,bokP. clear - Pos Lb. destruct b0 as [|[|[|[|]]]];cbn;repeat split;try discriminate;try lia;intros;lia. }
   destruct Vt as ((Vt & Kt & Ht & Qt) & Ut & Acc). rewrite <-Vt in M.
   destruct (cross_frozen 8 (S v) t K1 v 1 z b0 s KV 0 (3+(z+train_size t (S v))) _ ltac:(lia) ltac:(lia) Acc M ltac:(rewrite Kt,Ht,Qt;reflexivity)) as (a & len & st & Step & Good & _ & _ & Len).
   exact (Done _ _ _ KV _ _ Step ltac:(cbv beta;rewrite tape_walk.zeros_inf;reflexivity) Good ltac:(lia) ltac:(lia)).
Qed.
