From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e36_res lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3e196_born lin3e354_birth lin3e360_range lin3e359_return lin3e359_end lin3e360_pair lin3e361_train lin3e361_merge lin3e361_zero lin3e483_uniform lin3e83_law lin3e484_tag lin3e480_early lin3e484_both lin3e360_open lin3e361_end lin3e485_same lin3e213_contact lin3e365_merge lin3e365_start lin3e365_anchor lin3e483_join lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition saved ka v c b :=
 let q:=PK ka in let g:=gap_at_six ka in
 birth_cost (P0K ka) c /\ c<=4 /\ Z.of_nat b=leftE ka 4 c v /\
 short_space q g /\ long_space q b /\
 (Z.of_nat (zerosE q g b)=Z.of_nat b+lin3e213_contact.base (sizeE q)-valueE q g /\
  12*p4 (sizeE q)<=Z.of_nat (remainE q g b))%Z.
Definition at_eight m Fb R b h :=
 let ka:=S m+2 in
 stackE (PK ka) (gap_at_six ka) b (from_index m Fb 8)
    [2;Z.to_nat (amount ka 6)] (suffix12 m R h).
Theorem save_early m Fb R v h :
 let ka:=S m+2 in
 10<=ka -> (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 exists c b, saved ka v c b /\ start4_at m Fb R v h -[tm]->+ at_eight m Fb R b h.
Proof.
 intros ka K V. assert (H:3<=ka) by lia.
 assert (J:4+3<=i0K ka) by (unfold i0K;pose proof (Nat.div_mod ka 2 ltac:(lia));
    pose proof (Nat.mod_upper_bound ka 2 ltac:(lia));lia).
 destruct (early_descent ka 4 v H ltac:(lia) (Z.le_trans _ _ _ (funds_next ka H) V))
   as (c & y & b & B & C & (Y & _) & (E & _) & T).
 pose proof (proj1 (early_bounds ka 4 c H ltac:(lia) B)) as L. rewrite <-Y in L.
 assert (A:paid_before ka 4 y b (from_index m Fb 8) (suffix12 m R h) (start4_at m Fb R v h)).
 { eapply (before_return ka 4 c y b v _ _ _ H J B Y L V E).
   unfold start4_at. rewrite take_pair by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
   pose proof (T (from_index m Fb 6) (trainE (next_size (P0K ka)) h R)) as Run.
   rewrite take_pair in Run by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
   exact Run. }
 destruct A as (j & g & t & Bj & _ & G & U & _ & F & P & Z & Run).
 assert (Eq:gap_at_six ka=g).
 { pose proof (proj1 (retreat_rem ka 4 _ _ j H J B Y L Bj)) as EqR.
   unfold gap_at_six. change (4+2) with 6 in EqR. rewrite <-EqR,<-G,Nat2Z.id. reflexivity. }
 pose proof (PZ ka H). pose proof (lZ ka H).
 assert (I:Z.to_nat (amount ka 6)=t).
 { rewrite (proj1 (pre_amount ka 6 H J)).
   rewrite (birth_round (P0K ka) _ ltac:(lia) Bj) in U.
   change (Z.of_nat t=early_amount ka 6) in U. rewrite <-U,Nat2Z.id. reflexivity. }
 exists c,b. unfold saved,at_eight. cbv zeta. fold ka. rewrite Eq,I.
 exact (conj (conj B (conj C (conj E (conj F (conj P Z))))) Run).
Qed.
Theorem save_both m Fb R v h :
 let ka:=S m+2 in
 6<=ka -> (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 exists c b, saved ka v c b /\ start4_at m Fb R v h -[tm]->+ at_eight m Fb R b h.
Proof.
 intros ka K V. destruct (le_dec 10 ka) as [A|A].
 - exact (save_early _ _ _ _ _ A V).
 - destruct (fits_open ka K) as (J & F).
   destruct (proj2 (align_open ka K) ltac:(lia)) as (a & E).
   destruct (anchor_eight m Fb R 9 a v h J F ltac:(lia) E V)
     as (c & b & g & (B & C & G & Y & P & Q & W) & Path).
   fold ka in B,G,Y,P,Q,W.
   rewrite (regular_gap ka a c K E B) in Y.
   assert (D:gap_at_six ka=g) by (unfold gap_at_six;lia).
   assert (U:amount ka 6=tok1 ka (i0K ka+a)).
   { rewrite <-E. apply (aligned_amount ka a 9 ltac:(lia) F ltac:(lia)). }
   exists c,b. unfold saved,at_eight. cbv zeta. fold ka. rewrite D,U.
   exact (conj (conj B (conj C (conj G (conj P (conj Q W))))) Path).
Qed.
