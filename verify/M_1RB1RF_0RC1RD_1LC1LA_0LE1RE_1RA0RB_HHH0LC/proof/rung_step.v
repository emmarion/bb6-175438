(* One step of the register down the rungs of a short word, with a margin, from either side. *)
From BusyCoq Require Import Individual62.
From Coq Require Import List ZArith Lia.
From L3 Require frozen_contact frozen_contact_table frozen_v level_kind margin_range reading_step reading_table register_cells register_climb
 register_jump register_residue register_state rung_need rung_wake size_costs train_left train_step row_after_cut.
From L3 Require Import frozen_word margin_law.
Import register_jump frozen_word register_cells rung_wake rung_need frozen_v_start margin_law reading_table reading_step register_residue
 margin_range train_step register_state.
Local Open Scope nat_scope.
Import frozen_contact_table frozen_contact.
Definition firstB (b:bool) s z a := prepared (if b then FromEven else FromE) (N.to_nat z) s a.

(* What the contact makes of a short word p with too little room in front of an older word of size p+1: a gap z, the gaps ms of the lost sizes, the word of its
   rung w and the train of the older word. Behind an even gap (b) the word is opened and lives one round earlier. A life makes no cells, so z pays for the contact. *)
Definition onTwo p g1 g2 (t:side) : side := fzB p ([S0]^^(N.to_nat g1) *> fzB (p+1) ([S0]^^(N.to_nat g2) *> t)).
Lemma rung_contact b p w g1 g2 : let i:=topB b p-w in let e:=N.to_nat (g1+8*LpN w-needB b p) in let g:=N.to_nat (g2-wakeNeed (p+1) (p+1)) in
  holdsB b p w g1 -> (wakeNeed (p+1) (p+1)<=g2)%N -> exists z ms,length ms=i /\ Forall (rungGap w e i) (z::ms) /\
  let beh:=fun t=>trainR (map N.to_nat ms) (fzB w ([S0]^^(N.to_nat (gapY w (p+1) e)) *> train Short (p+1) g t)) in
  impact (if b then FromEven else FromE) (onTwo p g1 g2) beh (N.to_nat z) /\
  forall m,isWord beh m -> fzcl p+N.to_nat g1+6+(fzcl (p+1)+N.to_nat g2+6)<=m+16*N.to_nat z+1000.
Proof.
  intros i e g ((Hw & Hp) & B & Eg) CG. fold e in B. pose proof B as (_ & B2). pose proof (LpN_eq w) as Nw.
  assert (T:topB b p<=p<=topB b p+1 /\ w+i=topB b p) by (unfold i,topB in *;destruct b;lia). destruct T as (T & Wi).
  destruct (rung_life w (p+1) e g Hw B ltac:(lia) i) as (z & ms & Len & F & Life). exists z,ms. split;[exact Len|]. split;[exact F|]. cbv zeta in Life|-*. rewrite Wi in Life.
  replace (N.to_nat (wakeNeed (p+1) (p+1))+g) with (N.to_nat g2) in Life by (unfold g in *;lia). pose proof (wake_room (topB b p) p ltac:(lia)) as N0. fold (needB b p) in N0.
  pose proof (word_app _ _ _ _ (word_gap (N.to_nat g1)) (word_fzB (p+1) (N.to_nat g2))) as Far.
  rewrite fzcl_eq in N0|-*. pose proof (grow_i w i) as Gr. rewrite Wi in Gr. destruct b.
  - destruct (fzr_split p ltac:(lia)) as (A & EA & EF). rewrite fresh_blk in EA. rewrite EF in N0|-*. specialize (Life 1 (N.to_nat g1) A (le_n 1) EA ltac:(cbn [rl rtl] in *;unfold e,topB in *;lia)).
    split;[exists A;eexists;refine (conj _ Life);intro t;unfold onTwo,fzB,frozen_v.fzV;rewrite EF;reflexivity|].
    intros m W. pose proof (life_cells _ _ _ _ _ _ Life Far W). cbn [rl rtl]. lia.
  - specialize (Life 0 (N.to_nat g1) (fzr p) (le_0_n 1) (fzr_eq p) ltac:(cbn [rl rtl] in *;unfold e,topB in *;lia)). rewrite Nat.sub_0_r in Life.
    split;[exact (ex_intro _ (fzr p) (ex_intro _ _ (conj (fun t=>eq_refl) Life)))|].
    intros m W. pose proof (life_cells _ _ _ _ _ _ Life Far W). cbn [rl rtl]. lia.
Qed.
Local Opaque BQ.
(* The side determines only the first contact. In both cases the head
   digit is then 1-x and the size one more than the width. *)
Lemma enter_rung (b:bool) r X x v s z :
  x<=1 -> (1<=r)%Z -> (256<=X)%Z ->
  (8<=Z.of_N z<=32*X-40)%Z ->
  frontAt x r X (if b then F1 else FE) v 0 s ->
  exists a c, firstB b s z a /\ margin r X KE (1-x) (v+1) c a.
Proof.
  intros Hx R A U H.
  set (c := rN (if b then z+3 else z)). set (t:=if b then FromEven else FromE). set (h:=if b then 1-x else x). set (q:=lag (if b then F1 else FE) x+v).
  assert (To:headOf (contact t) h=1-x /\ sizeOf (contact t) h q=v+1) by (clear - Hx;unfold t,h,q;destruct b,x as [|[|x]];cbn;lia).
  destruct (contact_margin r X t h q 0 s (N.to_nat z) c R A
    ltac:(destruct b;exact H) ltac:(lia) ltac:(unfold t;destruct b;cbn [sourceK isV];lia)
    ltac:(clear;unfold t,c,contactResidue,bokP,bres,rN,valueOf;destruct b;cbn [accepts contact turn more plus];
      rewrite ?reading_table.p4_1;intuition lia)) as (a & E & M & _).
  rewrite (proj1 To),(proj2 To) in M. exists a,c. destruct b;exact (conj E M).
Qed.

(* The contact leaves markers, the short word on its rung and the older word as a train with a short end,
   and each has its own law: train_low, read_frozen and train_step. *)
Theorem ladder_step b r P p w x v s g1 g2 :
  let top:=topB b p in let e:=(g1+8*LpN w-needB b p)%N in let g:=(g2-wakeNeed (p+1) (p+1))%N in
  x<=1 -> (1<=r)%Z -> 128<=P -> p+1<=P ->
  holdsB b p w g1 -> (wakeNeed (p+1) (p+1)<=g2)%N ->
  margin_range.ranged P g ->
  frontAt x r (p4 P) (if b then F1 else FE) v 0 s ->
  exists A a,level_kind.StepM s (onTwo p g1 g2) A a /\ frontAt x r (p4 P) FV (v+top+p+6) (rN g) a.
Proof.
  intros top e g Hx R0 L J ((Hw & Hp) & B & Eg) CG Bg H. pose proof (big_price _ L) as X. fold top in Hp. fold e in B,Eg. set (i:=top-w).
  assert (T:top<=p<=top+1 /\ w+i=top) by (unfold i,top,topB in *;destruct b;lia). destruct T as (T & Wi). pose proof B as (B1 & B2). pose proof (LpN_eq w) as Nw. pose proof (register_climb.Lp_ge w) as Wh.
  destruct (rung_contact b p w g1 g2 (conj (conj Hw Hp) (conj B Eg)) CG) as (z & ms & Len & F & Im). fold top e g i in Len,F,Im.
  assert (Six:forall j,(Z.of_N (6*LpN j)+2=2*p4 (S j))%Z) by (intro j;pose proof (register_size.LpN_Z j) as E;lia).
  assert (Up:forall j k,j<=k -> (Z.of_N (6*LpN j)<=Z.of_N (6*LpN k))%Z) by (intros j k I;pose proof (word_top.LpN_mono j k I);lia).
  pose proof (Six p) as Sp. pose proof (Up w p ltac:(lia)) as Lw. pose proof (register_size.compare_p4 (S p) P ltac:(lia)) as Fit.
  assert (Gap:margin_range.ranged P (gapY w (p+1) (N.to_nat e)-wakeNeed w w)).
  { unfold margin_range.ranged. pose proof (word_block.LpN_S p) as LS. unfold gapY. rewrite Nat.add_1_r,LS. clear - B2 Nw Sp Lw Fit. lia. }
  (* every gap has its blanks and fits under the price of P *)
  assert (F0:Forall (fun g=>(8<=Z.of_N g<=32*p4 P-40)%Z) (z::ms)).
  { refine (Forall_impl _ _ F). intros y [->|(j & Hj & ->)];[lia|]. pose proof (Up w j ltac:(lia)). pose proof (Up j p ltac:(lia)). lia. }
  pose proof (Forall_inv F0) as Z0. cbv beta in Z0.
  assert (F2:Forall (margin_range.ranged P) ms) by (refine (Forall_impl _ _ (Forall_inv_tail F0));unfold margin_range.ranged;intros y G;lia).
  assert (Yb:(wakeNeed w w<=gapY w (p+1) (N.to_nat e))%N) by (clear;unfold gapY;lia).
  set (y:=gapY w (p+1) (N.to_nat e)) in *. clearbody y g i. clear F F0 Eg B B1 B2 Nw Six Up.
  destruct (enter_rung b r _ x v s z Hx R0 X Z0 H) as (a & c & Ea & Ma).
  destruct (train_low r _ KE (1-x) ms R0 X ltac:(discriminate) F2 (v+1) c a Ma) as (a1 & E1 & M1 & _). rewrite Len in M1.
  replace (v+1+i) with (1-(1-x)+(v+1+i-x)) in M1 by lia.
  destruct (train_step.read_frozen r r P (p4 P) FromE (1-x) (v+1+i-x) _ w a1 y ltac:(lia) R0 R0 L X
    ltac:(cbn;lia) ltac:(cbn [train_size];lia) ltac:(cbn [train_size];split;[|split;[|exact Yb]];lia) Gap
    (fun _ _=>I) (fun _ _ _ H=>H) M1) as (a2 & E2 & M2).
  destruct (train_step.train_step r P K1 (1-(1-x)) (v+1+i-x+w+3) _ a2 (p+1) Short (N.to_nat g) KV (1-(1-x)) (v+1+i-x+w+3+(p+1)+3) (rN g)
    R0 X ltac:(discriminate) ltac:(lia) M2
    ltac:(rewrite N_nat_Z;exact Bg) ltac:(rewrite Nnat.N2Nat.id,(Nat.add_comm (v+1+i-x+w+3+(p+1)) 3);reflexivity)) as (t & E3 & Mt & _).
  pose proof (StepOKL_trans _ _ _ _ _ _ _ E1 (StepOKL_trans _ _ _ _ _ _ _ E2 E3)) as Tail.
  do 2 eexists. split.
  - refine (first_join _ _ _ _ _ _ _ (impact_first _ _ _ _ _ _ _ _ Ea (word_app _ _ _ _ (word_fzB p _) (word_fzB (p+1) _)) (proj2 Im _ (proj1 Tail)) (proj1 Im)) Tail).
  - unfold frontAt. cbn [lag fK headDigit]. replace (1-(1-x)) with x in Mt by lia.
    replace (2-x+(v+top+p+6)) with (v+1+i-x+w+3+(p+1)+3) by lia. exact Mt.
Qed.
