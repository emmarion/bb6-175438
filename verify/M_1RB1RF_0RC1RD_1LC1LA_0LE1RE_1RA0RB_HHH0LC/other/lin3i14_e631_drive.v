From BusyCoq Require TM.
From L3 Require lin3w_wipe.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e299_loose lin3e306_contact lin3e306_descend lin3e41_tow lin3e525_relay lin3e526_path lin3e537_drive lin3e539_limit lin3e539_unwind lin3e540_touch lin3r_round lin3e525_bridge lin3i14_e631_table lin3e631_shape lin3e626_kind lin3i14_e626_kind lin3e610_shift lin3e9_ret lin3e13_turn lin3e20_asc lin3e42_fast.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem occupied_return n Fb Q ds ss C x v c s p R :
 let k:=level n in let r:=atDate k Q in let q:=PEof C in
 roomAt n Q -> RegA C -> (0<=x /\ 4*x<=4^Z.of_nat C)%Z ->
 evenReady s p q -> suffix s p=den R 0inf ->
 drives (upperP k) ds ss r C x v ->
 freeAt n Fb R Q (zoneT ds ss [loose C v]) c ->
 exists T y dst, suffix (evenKind s) (evenWidth s p q)=den T 0inf /\
 payBand p q y /\ c -[tm]->+ dst /\
 freeAt n Fb T (S Q) (refill ds ss r (y+2)) dst.
Proof.
 intros k r q Room RC [L U] Size Eq D0 F.
 destruct (free_up _ _ _ _ _ _ F) as (a & m & Y0 & Data & A & B & ->).
 destruct (D0 a m Y0 A B (freeLeft n Fb Q) R)
   as (mid & Move & H).
 destruct (unwind_contact _ _ _ _ _ _ _ _ _ _ _ H) as ((Band & Ready) & Bs & Ge & E & Gap).
 pose proof (point_bound C x (left_gap C v) RC L U (proj1 Band)) as Cap.
 destruct (even_table s p q _ _ (freeLeft n Fb Q) Bs Size Band Ready Cap)
   as (T & R0 & Us & b & y & Tail & Ge0 & J & Pay & Run & G).
 rewrite Eq in Run. unfold contact_at in E. fold q in E. rewrite <-E in Run.
 specialize (Gap (y+2) T (upperP k)).
 replace (y+2-2) with y in Gap by lia.
 rewrite <-G,<-lin3e9_ret.gapsR_app in Gap.
 rewrite <- (lin3e13_turn.rs_tl0_rep (N.to_nat (b-2)) _) in Gap.
 assert (Big:ge2 (Us++Bs)) by (unfold ge2;apply Forall_app;exact (conj Ge0 Ge)).
 destruct (shift_room_word n Fb Q a m (Us++Bs) (repeat Tp (S (N.to_nat (b-2)))) _ T _
    Room Data Big eq_refl Gap) as (last & Path & Out).
 exists T,y,last. split;[exact Tail|]. split;[exact Pay|]. split;[|exact Out].
 refine (progress_trans _ _ _ _ Move (progress_trans _ _ _ _ Run _)).
 unfold Walk. unfold lin3w_wipe.CHr in Path.
 pose proof (lin3r_round.rs_repP (S (N.to_nat (b-2))) [] (den R0 0inf)) as Z0.
 rewrite app_nil_r in Z0. rewrite Z0 in Path.
 replace (N.to_nat b) with (S (S (N.to_nat (b-2)))) by lia. exact Path.
Qed.
