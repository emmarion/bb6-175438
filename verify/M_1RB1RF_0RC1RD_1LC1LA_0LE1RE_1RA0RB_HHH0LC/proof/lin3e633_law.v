From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third e246_to_h10_exit e246_to_i25_sizes
 e252_to_e391_range e394_to_e633_odd e39_to_w08_pow e426_to_f44_endv e491_to_e706_join e558_to_h89_step e585_to_e684_depth e631_drive_to_drive
 e74_to_e196_spill.
From BusyCoq Require TM.
From L3 Require lin3e221_loop.
Import lin3e221_loop lin3e279_rows lin3e529_join lin3e540_touch lin3e582_path lin3e626_close lin3e91_chain.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From L3 Require lin3e41_tow lin3e93_sweep.
Import lin3e223_place lin3e626_kind lin3e626_leaf lin3e620_light lin3e525_bridge lin3e615_edit lin3e20_zone lin3e41_tow lin3e42_fast lin3b2_rle
 lin3e525_relay lin3e631_drive lin3e631_shape lin3e539_unwind lin3e299_loose lin3e633_odd lin3e633_edit lin3e633_marker lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque child_size atDate freeAt newRows lin3e628_ratio.stableSize.
Section Far. Context {ic:lin3e476_step.Far}.
Inductive mechanism := Short (rho:nat) | Occupied.
Definition kindAfter m s :=
 match m with Short rho=>nextKind s rho | Occupied=>evenKind s end.
Definition widthAfter m s p q :=
 match m with Short rho=>nextSize s p q rho | Occupied=>evenWidth s p q end.
Inductive farPlan (k Q:nat) (s:suffixKind) (p:nat) (R:list run) :
 mechanism -> nat -> list lev -> list lev -> Prop :=
 | by_short d ds row ss e b C :
    let r:=atDate k Q in let A:=d::ds in let B:=row::ss in let q:=child_size A in
    dP d=upperP k -> shortPath d ds row ss r ->
    RegA C -> q=S (Pnx C) -> shortInput s p q e b R ->
    farPlan k Q s p R (Short (contactDigit s b A B r)) (contactScale s q e)
      (zoneT A B []) (newRows A B r e)
 | by_marker ds ss C x v :
    let r:=atDate k Q in
    evenReady s p (PEof C) -> suffix s p=den R 0inf ->
    markerPlan (upperP k) ds ss r C x v ->
    farPlan k Q s p R Occupied (PEof C) (zoneT ds ss [loose C v]) (refill ds ss r 2).
Definition internal s := match s with Swept _=>False | _=>True end.
Lemma stays_inside m s :
 (m=Occupied -> internal s) -> internal (kindAfter m s).
Proof.
 destruct m as [rho|];[intro H|intro H;specialize (H eq_refl)].
 - destruct s;unfold kindAfter,nextKind.
   + repeat match goal with |- context[if ?b then _ else _] => destruct b end;exact I.
   + exact I.
   + destruct (Nat.even rho);exact I.
   + destruct (Nat.even rho);exact I.
 - destruct s;[contradiction|exact I|exact I|exact I].
Qed.
Theorem far_contact n Q s p R m q z w c :
 let k:=level n in let Fb:=Fb1R (S n) in
 roomAt n Q -> farPlan k Q s p R m q z w -> freeAt n Fb R Q z c ->
 internal (kindAfter m s) /\ (forall rho,m=Short rho -> rho<4) /\
 exists Rt v dst, suffix (kindAfter m s) (widthAfter m s p q)=den Rt 0inf /\
 payBand p q v /\ c -[tm]->+ dst /\ freeAt n Fb Rt (S Q) (paidRows v w) dst.
Proof.
 intros k Fb Room Plan Free.
 destruct Plan as [d ds row ss e b C r A B q D T G J H|ds ss C x v r S0 E U].
 - split;[apply stays_inside;discriminate|]. split.
   + intros rho Eq. injection Eq as <-. unfold contactDigit.
     destruct (bres_spec (leafReading A B r)) as (a & _ & W).
     destruct s;[apply Nat.mod_upper_bound;lia|exact W|exact W|exact W].
   + exact (odd_entry n Q s p e b d ds row ss R c Room D T (short_light _ _ _ _ _ C G J T) H Free).
 - split;[apply stays_inside;intro;exact (proj1 S0)|]. split;[discriminate|].
   destruct (marker_limit _ _ _ _ _ _ _ U) as [G X].
   destruct (occupied_return _ _ _ _ _ _ _ _ _ _ _ _ Room G X S0 E (markerPlan_sound _ _ _ _ _ _ _ U) Free)
     as (Rt & y & dst & Tail & Band & Path & Out).
   exists Rt,y,dst. rewrite pay_refill. exact (conj Tail (conj Band (conj Path Out))).
Qed.
End Far.
