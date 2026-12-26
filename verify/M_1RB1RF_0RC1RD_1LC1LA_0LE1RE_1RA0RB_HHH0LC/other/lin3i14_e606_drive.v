From BusyCoq Require Helper TM.
From Coq Require Import List ZArith NArith Arith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3c3_marker lin3e203_ret lin3e20_zone lin3e216_room lin3e221_loop lin3e223_place lin3e299_loose lin3e306_contact lin3e306_descend lin3e306_gap lin3e359_return lin3e371_end lin3e371_row lin3e41_tow lin3e476_step lin3i14_e476_step lin3i14_e491_instances lin3e521_scale lin3e525_relay lin3e526_path lin3e529_room lin3e532_budget lin3e537_drive lin3e539_limit lin3e539_unwind lin3e540_touch lin3e9_inv lin3e398_chain lin3e240_guard lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque power p4 reward.
From L3 Require Import lin3i14_e602_drive lin3e606_debit.
Theorem marked_drive n Fb Q ds ss C x v c p bare j f :
 let i:=reserve_at bare j in
 let ka:=level n in let r:=atDate ka Q in let e:=dbHeight C p in
 roomAt n Q -> spacing C p -> e+3<=i ->
 drives (upperP ka) ds ss r C x v ->
 measured n Fb bare j f Q false p (zoneT ds ss [loose C v]) c ->
 exists b dst,b<=f /\ b mod 4=f mod 4 /\ c -[tm]->+ dst /\
 measured n Fb bare j b (S Q) true e (refill ds ss r (Z.to_nat (reward C p x v))) dst.
Proof.
 intros i ka r e Reset Space Budget D0 (Money & R & Eq & F).
 change (mk6 *> end_train p f (right_at bare j)=den R 0inf) in Eq.
 destruct (free_up _ _ _ _ _ _ F) as (s & m & Y0 & Data & A & B & ->).
 destruct (D0 s m Y0 A B (freeLeft n Fb Q) R)
   as (mid & Move & H).
 destruct (unwind_contact _ _ _ _ _ _ _ _ _ _ _ H) as ((Band & Ready) & Bs & Ge & E & Gap).
 pose proof (db_scale _ _ Space) as Size.
 destruct Space as (L & U).
 assert (D:p<e) by (unfold e;unfold PEof in *;clear - Size U;lia).
 destruct (spend i p e f D Budget Money) as (Room & Pay).
 set (h:=lin3e306_descend.left_gap C v).
 destruct (train_stop (PEof C) p (lin3e306_gap.deficit C x h) (contact_mass C x h)
   (ls (freeLeft n Fb Q) (btoks Bs)) f (right_at bare j) L ltac:(clear - U;lia)
   Band Ready ltac:(change (power e<=Z.of_nat f)%Z;clear - Room;lia))
   as (y & b & (Big & Token & Balance & Cost) & Run).
 rewrite Eq in Run. unfold contact_at in E. unfold h in Run. rewrite <-E in Run.
 destruct (store_train e b (right_at bare j) y (right_finite bare j)) as (T & Store & _).
 specialize (Gap y T (upperP ka)). unfold stored in Store. rewrite <-Store in Gap.
 change (p4 (S e)<=Z.of_nat y)%Z in Big.
 assert (Y:3<=y).
 { pose proof (compare_p4 1 (S e) ltac:(lia)) as U1.
   change (4<=p4 (S e))%Z in U1. clear - U1 Big. lia. }
 destruct (shift_room n Fb Q s m Bs y (trainE e b (right_at bare j)) T _ Reset Data Ge Y Gap)
   as (dst & Path & Out).
 pose proof (debt_nonnegative (PEof C) p (lin3e306_gap.deficit C x h)
    ltac:(unfold scales4;clear - U L;lia) (proj2 Band)) as Nonneg.
 exists b,dst. split;[clear - Cost Nonneg;lia|].
 split;[exact (gap_mod _ _ _ Cost (fresh_mod _ _ _))|]. split.
 - exact (progress_trans _ _ _ _ Move (evstep_progress_trans _ _ _ _ Run Path)).
 - split;[exact (Pay b Balance)|]. exists T. split;[exact Store|].
   change (Z.of_nat y=reward C p x v) in Token. rewrite <-Token,Nat2Z.id. exact Out.
Qed.
