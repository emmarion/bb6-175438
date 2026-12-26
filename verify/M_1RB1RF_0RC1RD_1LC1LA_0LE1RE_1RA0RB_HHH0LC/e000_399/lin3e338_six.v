From L3 Require lin3e257_measured lin3e259_block lin3e283_scheme lin3e319_cut lin3e322_return lin3e324_schedule lin3e337_keep lin3e38_up lin3e41_tow.
From Coq Require Import List Arith NArith ZArith Lia String.
From L3 Require Import lin3e319_cut lin3e41_tow lin3e257_measured lin3e259_block.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e38_up lin3e283_scheme lin3e322_return lin3e324_schedule.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e283_live.DatedInv currentR lin3e137_cnt.cntA lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lin3e318_path.at_choice lin3e316_turn.changed lin3e316_place.place_guard.
Local Opaque lin3e323_base.RootInv lin3e137_cnt.cntA.
Local Open Scope nat_scope.
Local Opaque lin3e259_block.indexAt lin3e259_block.waitingAt lin3e96_ind.Lres.
Local Opaque prefix5.
Local Opaque lin3e96_ind.nnL lin3e94_trunc.TrS.
From L3 Require Import lin3e41_tow lin3e337_keep.
Local Open Scope nat_scope.
Definition entry_row :=
 hd ([],0%N,None,None) (rows_at [lowD 5 3] stamp5 196 (currentR 5 8 196) post196).
Definition below_six Rt :=
 leftover (lowD 5 3) (prefix5 (196+1)) (rsOf entry_row)
  (rest_row (dP (lowD 5 3)) entry_row Rt).
Local Opaque Keep leftover rest_row.
