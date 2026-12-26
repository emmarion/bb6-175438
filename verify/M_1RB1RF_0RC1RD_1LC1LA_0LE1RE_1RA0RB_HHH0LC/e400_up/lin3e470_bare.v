From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e105_skel lin3e20_zone lin3e221_loop lin3e233_train lin3e279_rows lin3e299_loose lin3e338_segment lin3e366_train lin3e386_fund lin3e388_link lin3e38_lvl lin3e390_depth lin3e394_scale lin3e401_six lin3e409_rows lin3e419_tune lin3e426_rows lin3e428_rows lin3e429_limit lin3e469_join lin3e470_bound lin3e470_length lin3e470_plan lin3e51_wakef lin3e77_real.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_lvl lin3e221_loop lin3e386_fund lin3e390_depth lin3e388_link lin3e394_scale lin3e401_six lin3e233_train lin3e366_train lin3e279_rows lin3e409_rows lin3e20_zone lin3e419_tune lin3e426_rows lin3e428_rows lin3e429_limit lin3e299_loose.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e454_base.bottomSix.
From L3 Require Import lin3e38_lvl.
Local Open Scope nat_scope.
Local Opaque lin3e283_scheme.rows_at outputB lin3e227_relay.balanceAt lin3e316_place.behind lin3e41_tow.TInv lin3e283_scheme.scheduled lin3e285_index.payable_at.
From L3 Require Import lin3e469_join lin3e470_bound lin3e470_plan lin3e470_length lin3e338_segment lin3e105_skel lin3e77_real lin3e51_wakef.
Local Open Scope nat_scope.
Definition last_height := height (threeD 6 3) (returnSize 2) remSix.
Definition tower6 := descriptors 3 (payTable 6 0).
Lemma bare_number : bare_size tower6 last_height=S terminal6.
Proof.
 assert (H:Z.of_nat last_height=48472323%Z).
 { change (Z.of_nat (S (remSix+S (acrossSize 2)))=48472323%Z).
   rewrite Nat2Z.inj_succ,end_size_six. reflexivity. }
 assert (J:Z.of_nat (child_size tower6)=64309929%Z).
 { change (Z.of_nat (S (Pnx (PL 6 4)))=64309929%Z).
   rewrite Nat2Z.inj_succ,label6. reflexivity. }
 unfold bare_size,sizeD,z3,terminal6. lia.
Qed.
Lemma bare_terminal R v : capped_bare tower6 last_height v R ->
 den R 0inf=fzB terminal6 0inf.
Proof.
 intros [[W _] _]. rewrite <-W,bare_number. apply WOv_fzB.
 unfold terminal6. lia.
Qed.
Lemma loose_label r : at_loose (Pnx (PL 6 4)) r=loose6 (Z.of_nat r).
Proof. unfold at_loose,loose6. rewrite label6. reflexivity. Qed.
Lemma rho_small g : rN g<4.
Proof. unfold rN. pose proof (N.mod_lt g 4 ltac:(discriminate)). lia. Qed.
Local Opaque runsZ loose loose_gap at_loose SectionR rN loose6.
Lemma seal_loose u R :
 let Q:=Pnx (PL 6 4) in
 loose_offer Q u -> den R 0inf=fzB terminal6 0inf ->
 exists T r, r<4 /\ SectionR [loose6 (Z.of_nat r)] (runsZ Q [loose Q u] R) T /\
   den T 0inf=fzB terminal6 0inf.
Proof.
 intros Q Gap W. exists R,(rN (loose_gap Q u)). split;[apply rho_small|].
 split;[|exact W]. rewrite <-loose_label.
 exact (loose_section Q u R (regPL 6 5 ltac:(lia)) Gap).
Qed.
Local Opaque lin3e258_forecast.forecast lin3e391_column.column_input capped_bare loose_offer.
Lemma recorded_loose n p w base rest :
 let ka:=level n in let Q:=Pnx (PL ka 4) in let ds:=descriptors 3 (payTable ka w) in
 last_record n p w base rest ->
 exists R v a, capped_bare ds (height (threeD ka 3) (returnSize n) p) v R /\
 loose_offer Q a /\ rest=runsZ Q [loose Q a] R.
Proof.
 intros ka Q ds (R & v & u & src & dst & Offer & Train & (_ & Gap & _) & _ & _ & _ & _ & _ & E & _).
 cbn [fst snd] in Gap.
 exists R,v. eexists. exact (conj Train (conj Gap E)).
Qed.
Theorem loose_end base rest :
 last_record6 base rest ->
 exists R r, r<4 /\ SectionR [loose6 (Z.of_nat r)] rest R /\ den R 0inf=fzB terminal6 0inf.
Proof.
 intro H.
 destruct (recorded_loose 2 remSix 0 base rest H) as (R & v & a & Train & Gap & ->).
 exact (seal_loose a R Gap (bare_terminal R v Train)).
Qed.
